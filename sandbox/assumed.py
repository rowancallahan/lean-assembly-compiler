#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""assumed.py OUT DIR CHECK ..: after build.sh and test.py: the machine is stopped at four places of a way into ring 3 and back: when `enter` of around.S is called, at `once` of way.S, behind its `save`, and when `enter` goes back. Each time its memory and registers go to DIR, and CHECK .. DIR is run (level/real_assumed.sh: what level/Joined.lean assumes of around.S, computed by Lean). For programs that do as they should, for a child of a child, and for hostile ones. PLANT=rip, cs, reg or mark: a byte is changed in the file, and the check must fail. Needs 6 GiB. UNPROVEN test glue."""
import os, re, subprocess, sys
import numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); O, D = (os.path.abspath(a) for a in sys.argv[1:3]); CHECK = sys.argv[3:]; PLANT = os.environ.get("PLANT", ""); sys.argv[1:] = [O, O]      # obey.py and test.py read them
import disk, obey, test
START, V, W, SIZE = obey.START, obey.V, obey.W, obey.SIZE
# line, which of its ways (0 is the first)
WAYS = [("r:0-92159 w:83968-92159 script x", 0), ("r:84000-84009 w:84104-84111 io", 5), ("r:84000-84009 w:84104-84111 deep", 9), ("r:84000-84009 w:84104-84111 deep", 21), ("mark", 0), ("iopl", 0), ("irfl", 0), ("badstk", 0), ("loop_", 1)]
def registers(m):
    t = m.monitor("info registers"); n = lambda k: int(re.search(rf"\b{k} ?= ?([0-9a-f]+)", t)[1], 16)
    seg = lambda k: [int(x, 16) for x in re.search(rf"\b{k} ?=\s*([0-9a-f]+) ([0-9a-f]+) ([0-9a-f]+)", t).groups()]; table = lambda k: [int(x, 16) for x in re.search(rf"\b{k}= +([0-9a-f]+) ([0-9a-f]+)", t).groups()]
    return [n(r) for r in "RAX RCX RDX RBX RSP RBP RSI RDI".split()] + [n(f"R{i}") for i in range(8, 16)] + [n("RIP"), n("RFL"), seg("CS")[0], seg("SS")[0], n("CR0"), n("CR3"), n("CR4"), n("EFER"), *table("GDT"), *table("IDT"), *seg("TR")[1:], seg("LDT")[0], n("DR7")]
def main():
    os.makedirs(D, exist_ok=True); more = obey.programs(); names = sorted({l.split()[-1 if l.split()[0][1:2] != ":" else 2] for l, _ in WAYS} | {"script"}); own = [n for n in names if n.upper() not in more]
    for n in own: test.program(n)
    img = D + "/disk"; disk.make(img, f"{O}/sandbox.efi", {n.upper(): open(f"{O}/s/p_{n}", "rb").read() for n in own} | {n: f for n, (_, f) in more.items()})
    ram_file = f"/dev/shm/assumed{os.getpid()}"; done = 0
    m = obey.Machine(img, ("-machine", "memory-backend=ram", "-object", f"memory-backend-file,id=ram,size=1G,mem-path={ram_file},share=on", "-gdb", f"unix:{D}/gdb,server=on,wait=off"), mem="1G")
    try:
        g = obey.Gdb(f"{D}/gdb"); g.ask(b"?"); ok = lambda q: (lambda r: r == b"OK" or sys.exit(f"{q}: {r}"))(g.ask(q)); ram = np.memmap(ram_file, np.uint8, "r")
        def to(a):      # run on to the address a
            ok(b"Z1,%x,1" % a); r = g.ask(b"c"); assert r[:1] in b"TS", r; assert registers(m)[16] == a; ok(b"z1,%x,1" % a)
        to(START + obey.loop_()); base = (START + g.read8(START + V + 16)) % 2 ** 64; R = base + W; boss = int.from_bytes(ram[base + V + 112:base + V + 120].tobytes(), "little"); assert boss % (1 << 21) == 0 < boss and R + SIZE <= len(ram)
        l = subprocess.run(["objdump", "-dw", "-M", "intel", f"{O}/s/ring.o"], check=True, capture_output=True, text=True).stdout; end = int(re.search(r"<leave>:.*?\n\s*([0-9a-f]+):[^\n]*\bjmp\s+r15", l, re.S)[1], 16)
        def snap(k, whole=False):
            with open(f"{D}/r{k}", "wb") as f:
                f.truncate(len(ram))
                for a, n in ((0, len(ram)),) if whole else ((R, SIZE), (boss, 1 << 21)): f.seek(a); f.write(ram[a:a + n])
        def prompt(): g.s.sendall(b"$c#63"); m.until("\n$ "); g.s.sendall(b"\x03"); assert g.answer()[:1] in b"TS"
        prompt()
        for line, nth in WAYS:
            m.send(line + "\r")
            for _ in range(nth + 1):
                to(boss); r = registers(m)
                if _ < nth: assert g.ask(b"s")[:1] in b"TS"
            j, rest = divmod(r[1] - (START + W) - 0x1330000, 2048); assert rest == 0 and j < 4; snap(0)
            to(boss + 0x508F); s = registers(m); snap(1, True); to(boss + 0x5017); e = registers(m); snap(2); to(boss + end); snap(3)
            def plant(k, a): f = open(f"{D}/r{k}", "r+b"); f.seek(a); b = f.read(1)[0]; f.seek(a); f.write(bytes([b ^ 1])); f.close()
            {"": lambda: 0, "rip": lambda: plant(1, boss + 0x21000 - 40), "cs": lambda: plant(1, boss + 0x21000 - 32), "reg": lambda: plant(3, R + 0x1330000 + 2048 * j + 832 + 8 * 7), "mark": lambda: plant(3, boss + 0x8008 + 5)}[PLANT]()
            open(f"{D}/meta", "w").write(f"{j} {R} {boss} {s[3]} 40\n" + "\n".join(" ".join(map(str, x)) for x in (s, e)) + "\n")
            print(f"{line}, way {nth}: ", end="", flush=True); subprocess.run([*CHECK, D], check=True); done += 1
            m.send("\x03") if line.startswith("loop") else 0; prompt()
    finally:
        m.stop(); os.remove(ram_file)
        for k in range(4): os.path.exists(f"{D}/r{k}") and os.remove(f"{D}/r{k}")
    print(f"ok   {done} ways, {'PLANTED ' + PLANT if PLANT else 'every line of Handed and Taken is true on this image'}")
if __name__ == "__main__": main()
