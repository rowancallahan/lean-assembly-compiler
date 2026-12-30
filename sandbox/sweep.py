#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""sweep.py OUT nmi|mce [EVERY [FIRST]]: after test.py: an NMI, or an error of the hardware, at each instruction of the way into ring 3 and back (ring.S), one machine for each. It must never go on as if nothing had been: STOP, the firmware's own handler, or a reset. Which, and where, is counted. MEM and BOARD as in machine.py. UNPROVEN test glue."""
import os, re, socket, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import disk
from machine import Machine
O = os.path.abspath(sys.argv[1]); WHAT = {"nmi": "nmi", "mce": "mce 0 1 0xbe00000000000000 0x4 0 0"}[sys.argv[2]]; EVERY = int(sys.argv[3]) if len(sys.argv) > 3 else 1; FIRST = int(sys.argv[4]) if len(sys.argv) > 4 else 0
class Gdb:      # as little of its protocol as is needed
    def __init__(self, path): self.s = socket.socket(socket.AF_UNIX); self.s.settimeout(40); self.s.connect(path); self.b = b""
    def put(self, c): self.s.sendall(b"$" + c.encode() + b"#%02x" % (sum(c.encode()) % 256))
    def get(self):
        while not (m := re.search(rb"\$([^#]*)#..", self.b)): d = self.s.recv(4096); assert d, "the machine has ended"; self.b += d
        self.b = self.b[m.end():]; self.s.sendall(b"+"); return m[1].decode()
    def ask(self, c): self.put(c); return self.get()
def places():      # every instruction from `enter` to `iretq`, from `trap` to the last jump
    l = subprocess.run(["objdump", "-d", "-M", "intel", O + "/s/ring.o"], check=True, capture_output=True, text=True).stdout.split("\n"); on = False; r = []
    for x in l:
        if m := re.match(r"[0-9a-f]+ <(\w+)>:", x): on = m[1] in ("enter", "trap")
        elif on and (m := re.match(r"\s*([0-9a-f]+):\s+(?:[0-9a-f]{2} )+\s*(\S.*)", x)): r.append((int(m[1], 16), re.sub(r"\s+", " ", m[2]))); on = r[-1][1] != "jmp r15"      # behind it only what fills up
    assert sum("iretq" in t for _, t in r) == 2; return r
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
        assert m.monitor("info registers").split("RIP=")[1][:16] == f"{base + at:016x}"; m.monitor(WHAT); assert s.ask(f"z1,{base + at:x},1") == "OK"; s.put("c"); t = time.time(); end = ""
        while not end and time.time() - t < 16:      # a program that is not stopped ends after 10 s
            try: m.more()
            except AssertionError as e: assert "ended" in str(e), e; end = "reset"
            if "STOP" in m.text: end = "STOP"
            elif "Exception Type" in m.text: end = "the firmware's handler"
            elif "\n$ " in m.text: end = "GOES ON"
        return at, text, end or "silence"
    finally: m.stop(); os.remove(img); os.path.exists(g) and os.remove(g)
if __name__ == "__main__":
    disk.make(f"{O}/sweep.img", f"{O}/sandbox.efi", {"LOOP": open(f"{O}/s/p_loop_", "rb").read()}); base = boss(f"{O}/sweep.img"); l = places()[FIRST::EVERY]
    with ThreadPoolExecutor(3) as ex: r = list(ex.map(one, [(i, p, base) for i, p in enumerate(l)]))
    count = {}
    for at, text, end in r: count.setdefault(end, []).append(f"{at:#x} {text}")
    for e, v in count.items(): print(f"{len(v)} times {e}" + ("" if len(v) > 12 else ": " + "; ".join(v)))
    sys.exit("GOES ON" in count or "silence" in count)
