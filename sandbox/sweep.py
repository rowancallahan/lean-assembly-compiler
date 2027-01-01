#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""sweep.py OUT nmi|mce [EVERY [FIRST]]: after test.py: an NMI, or an error of the hardware, at each instruction of the way into ring 3 and back (around.S, way.S), one machine for each. It must never go on as if nothing had been: STOP, the firmware's own handler, or a reset. Which, and where, is counted. MEM and BOARD as in machine.py. UNPROVEN test glue."""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import disk
from machine import Machine, reach
O = os.path.abspath(sys.argv[1]); WHAT = {"nmi": "nmi", "mce": "mce 0 1 0xbe00000000000000 0x4 0 0"}[sys.argv[2]]; EVERY = int(sys.argv[3]) if len(sys.argv) > 3 else 1; FIRST = int(sys.argv[4]) if len(sys.argv) > 4 else 0
class Gdb:      # as little of its protocol as is needed
    def __init__(self, path): self.s = reach(path); self.s.settimeout(40); self.b = b""
    def put(self, c): self.s.sendall(b"$" + c.encode() + b"#%02x" % (sum(c.encode()) % 256))
    def get(self):
        while not (m := re.search(rb"\$([^#]*)#..", self.b)): d = self.s.recv(4096); assert d, "the machine has ended"; self.b += d
        self.b = self.b[m.end():]; self.s.sendall(b"+"); return m[1].decode()
    def ask(self, c): self.put(c); return self.get()
def places():      # every instruction from `enter` to the jump into way.S; `once`, `load`; the piece of the clock's interrupt (32 with this firmware) and `save`; from `leave` to the last jump
    r = [(0x4200, "push 0"), (0x4205, "push 32"), (0x420A, "jmp save")]      # by hand: way.S writes them as bytes, and objdump loses its place between two pieces
    for name, add, parts in (("ring", 0, ("enter", "leave")), ("way", 0x4000, ("once", "marks", "load", "save"))):
        l = subprocess.run(["objdump", "-dw", "-M", "intel", f"{O}/s/{name}.o"], check=True, capture_output=True, text=True).stdout.split("\n"); on = False
        for x in l:
            if m := re.match(r"[0-9a-f]+ <(\w+)>:", x): on = m[1] in parts
            elif m := re.match(r"\s*([0-9a-f]+):\s+(?:[0-9a-f]{2} )+\s*(\S.*)", x):
                at = int(m[1], 16); t = re.sub(r"\s+", " ", m[2])
                if on and t != "add BYTE PTR [rax],al": r.append((at + add, t))
                on = on and t != "jmp r15" and not (name == "way" and t.startswith("iretq")) and not (name == "ring" and t.startswith("jmp 508f"))      # behind it only what fills up
    assert sum("iretq" in t for _, t in r) == 2 and sum(t == "jmp r15" for _, t in r) == 1 and len(r) > 200, len(r); return sorted(r)
def boss(img):      # where it lies: the one page of ring 0 while ring 3 runs
    m = Machine(img)
    try:
        m.until("\n$ "); m.send("loop"); m.until("loop"); m.send("\r"); m.read(1)
        for _ in range(40):
            t = m.monitor("info mem"); o = [l for l in t.split("\n") if l.split() and l.split()[-1][0] != "u"]
            if len(o) == 1: return int(o[0][:16], 16)
        raise AssertionError("ring 3 was not seen")
    finally: m.stop()
def one(job):
    i, (at, text), base = job; img = f"{O}/sweep{i}.img"; os.link(f"{O}/sweep.img", img) if not os.path.exists(img) else None; g = img + ".gdb"; os.path.exists(g) and os.remove(g)
    m = Machine(img, ("-gdb", f"unix:{g},server=on,wait=off", "-snapshot"), may_stop=True, cpu="max,family=6,model=94")
    try:
        m.until("\n$ "); s = Gdb(g); s.ask("?"); assert s.ask(f"Z1,{base + at:x},1") == "OK"; s.put("c"); m.send("loop"); m.until("loop"); m.send("\r"); assert s.get()[0] in "ST"
        assert m.monitor("info registers").split("RIP=")[1][:16] == f"{base + at:016x}"; t = time.time(); end = ""
        try: m.monitor(WHAT); assert s.ask(f"z1,{base + at:x},1") == "OK"; s.put("c")
        except (BrokenPipeError, ConnectionResetError): time.sleep(1); assert m.p.poll() is not None, "no answer, but it runs"; end = "reset"      # at once, while the debugger still held it
        while not end and time.time() - t < 16:      # a program that is not stopped ends after 10 s
            try: m.more()
            except AssertionError as e: assert "ended" in str(e), e; end = "reset"
            if "STOP" in m.text: end = "STOP"
            elif "Exception Type" in m.text: end = "the firmware's handler"
            elif "\n$ " in m.text: end = "GOES ON"
            else:
                q = m.monitor("info registers") if time.time() - t > 2 else ""; rip = int(q.split("RIP=")[1][:16], 16) - base if q else 0
                if "HLT=1" in q and "CPL=0" in q and 0x4000 <= rip < 0x5000: end = f"halts in piece {(rip - 0x4000) // 16}"
        return at, text, end or "silence"
    except TimeoutError: raise AssertionError(f"not reached: {at:#x} {text}")
    finally: m.stop(); os.remove(img); os.path.exists(g) and os.remove(g)
if __name__ == "__main__":
    disk.make(f"{O}/sweep.img", f"{O}/sandbox.efi", {"LOOP": open(f"{O}/s/p_loop_", "rb").read()}); base = boss(f"{O}/sweep.img"); l = places()[FIRST::EVERY]
    with ThreadPoolExecutor(3) as ex: r = list(ex.map(one, [(i, p, base) for i, p in enumerate(l)]))
    count = {}
    for at, text, end in r: count.setdefault(end, []).append(f"{at:#x} {text}")
    for e, v in count.items(): print(f"{len(v)} times {e}" + ("" if len(v) > 12 else ": " + "; ".join(v)))
    sys.exit("GOES ON" in count or "silence" in count)
