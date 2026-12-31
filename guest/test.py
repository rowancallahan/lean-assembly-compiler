#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""test.py OUT: after sandbox/build.sh: the programs of this folder, made by gcc, by clang and by rustc, in the sandbox in QEMU. After each command the whole disk is compared with what it must be. Only disk images.
UNPROVEN test glue."""
import os, re, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); O = os.path.abspath(sys.argv[1]); sys.path.insert(0, H + "/../sandbox"); import disk, texts
from machine import Machine
T = texts.T; R, W = disk.P[1], disk.P[2]; os.makedirs(O + "/guest", exist_ok=True)
def made(name, file, cc="gcc", *more):
    p = f"{O}/guest/{name}"; print(subprocess.run([H + "/build.sh", p, H + "/" + file, *more], check=True, env={**os.environ, "CC": cc}, stdout=subprocess.PIPE, text=True).stdout.strip(), f"({'rustc' if file.endswith('.rs') else cc})"); return open(p, "rb").read()
FILES = {f"{c}{n}": made(f"{c}{n}", f"{f}.c", cc) for c, cc in (("G", "gcc"), ("C", "clang")) for n, f in (("HELLO", "hello"), ("BLOCK", "block"), ("TINY", "tiny"), ("EVIL", "hostile"))} | {"AVX": made("AVX", "hello.c", "gcc", "-mavx2"), "COUNT": made("COUNT", "count.rs")}
assert FILES["AVX"] != FILES["GHELLO"]
SIEVE = b"""fn mark(p, end) { i = p * p while i < end { [i] = 1 i = i + p } }
fn primes(end) {
  n = 0 i = 2
  while i < end { if [i] == 0 { n = n + 1 mark(i, end) } i = i + 1 }
  return n
}
print primes(20000)
"""
assert sum(all(n % k for k in range(2, int(n ** .5) + 1)) for n in range(2, 20000)) == 2262
class Box:
    def __init__(self, t, name):
        self.img = f"{t}/{name}"; disk.make(self.img, O + "/sandbox.efi", FILES); self.want = bytearray(open(self.img, "rb").read()); self.put(R[0], SIEVE)
        with open(self.img, "wb") as f: f.write(self.want)
        self.m = Machine(self.img); self.m.until("\n$ ", 120)
    def put(self, block, b): b = b.ljust(-(-len(b) // 512) * 512, b"\0"); self.want[block * 512:block * 512 + len(b)] = b
    def do(self, line, want):
        got = self.m.do(line, 240); assert got == want if isinstance(want, str) else re.fullmatch(want, got), (line, got, want); assert open(self.img, "rb").read() == self.want, (line, "the disk is not what it must be")
        print("ok  ", line, "|", got.strip()[-100:].replace("\n", " | "), flush=True)
def works(t, c):
    b = Box(t, c + "works")
    try:
        b.do(f"{c}hello a bc", "hello a bc\n42 8390656\n"); b.do(f"{c}hello", "hello\n42 8390656\n")      # 42 again: .data is new each time
        if c == "G": b.do("avx x", "hello x\n42 8390656\n"); b.do("count a sentence with five words", "5 words, 22 letters, the longest is sentence\n"); b.do("count", re.compile(r"count\.rs:\d+: not true: panic\nstatus 1\n"))
        b.do(f"{c}tiny fn f(n) {{ if n < 2 {{ return n }} return f(n-1) + f(n-2) }} print f(20)", "6765\n"); b.do(f"r:2 {c}tiny", "2262\n")
        b.do(f"{c}tiny x = 2 + 3 * 4 - 10 / 3 print x print -x % 4 print 1 < 2 and not", "11\n-3\nline 1: this variable has no value yet\nstatus 1\n"); b.do(f"{c}tiny print 1 / 0", "line 1: a division by 0\nstatus 1\n")
        b.do(f"{c}tiny", re.compile(r"tiny\.c:\d+: not true: RIGHTS->reads >= 1\nstatus 1\n"))
        first = disk.fill(W[0]); k = next(i for i, x in enumerate(first) if not 32 <= x < 127); b.put(W[0], b"one"); b.do(f"r:3 w:3 {c}block one", f"block {W[0]} was: {first[:k].decode()}\nnow: one\n"); b.put(W[0], b"two"); b.do(f"r:3 w:3 {c}block two", f"block {W[0]} was: one\nnow: two\n")
        b.do(f"r:3 {c}block three", re.compile(r"block\.c:\d+: not true: .*\nstatus 1\n"))
    finally: b.m.stop()
def hostile(t, c):
    b = Box(t, c + "evil"); e = f"r:2 w:3 {c}evil "
    try:
        b.do(e + "asks", "all refused\n")
        for w in "cli sti hlt in out out80 cr0 cr3 readcr3 cr4 dr7 rdmsr wrmsr lgdt lidt ltr invlpg wbinvd clts swapgs farcall".split(): b.do(e + w, T[13])
        for w in ("syscall", "sysenter"): b.do(e + w, re.compile(re.escape(T[13]) + "|" + re.escape(T[14])))      # which of the two depends on the processor
        for w in ("iret", "retf"): b.do(e + w, re.compile(re.escape(T[13]) + "|" + re.escape(T[10])))      # the second is QEMU 8.2: it reads the stack for these with the rights of ring 0, and SMAP forbids that (seen: without SMAP it is the first)
        for n in [0, 1, 2, 3, 4, 6, 8, 13, 14, 18, 31, 32, 33, 48, 64, 100, 127, 129, 130, 200, 254, 255]: b.do(f"{e}int {n}", T[13])
        b.do(e + "int 128", "STILL HERE\nstatus 3\n")      # a request that does not exist; the control: the table of `int` is right
        with ThreadPoolExecutor(1) as one:      # at the prompt the firmware has its own gates: ours are looked at while a program runs
            f = one.submit(b.do, e + "loop", T[8])
            while "CPL=3" not in (s := b.m.monitor("info registers")): assert not f.done()
            idt = int(re.search(r"IDT=\s*([0-9a-f]+)", s)[1], 16); f.result()
        g = [int(x, 16) for x in re.findall(r"0x([0-9a-f]{8})", b.m.monitor(f"xp /4wx {idt + 16 * 128:#x}"))]; gate = g[0] & 0xFFFF | g[1] & 0xFFFF0000 | g[2] << 32; assert len(g) == 4 and g[1] >> 8 & 0xFF == 0xEE, g      # a gate that ring 3 may call
        for a in (gate, gate + 1, idt, 0x100000, 0x7FFFFFF0, 0xFEE00000, 0): b.do(f"{e}jump {a}", T[12]); b.do(f"{e}look {a}", T[10]); b.do(f"{e}poke {a}", T[11])
        b.do(e + "sidt", re.compile("(sidt says .*\n)?(" + re.escape(T[12]) + "|" + re.escape(T[13]) + ")"))
        b.do(f"{e}jump {1 << 63}", re.compile(re.escape(T[13]) + "|" + re.escape(T[12]))); b.do(f"{e}poke {0x80000000}", T[11]); b.do(f"{e}poke {0x81000000}", T[11]); b.do(e + "rights", T[11]); b.do(e + "data", T[12]); b.do(e + "repmovs", T[11]); b.do(e + "repstos", T[11]); b.do(e + "repread", T[10]); b.do(e + "repdown", T[11])
        s = time.time(); b.do(e + "rep", "rep is right\n"); s = time.time() - s; assert s > 1, s; print(f"ok   {s:.1f} seconds in `rep` and the looks at what it did", flush=True)      # with a timer of 10 ms or so: some hundred interrupts
        b.do(e + "stack", re.compile(re.escape(T[10]) + "|" + re.escape(T[11])))
        b.do(e + "loud", re.compile(r"\.+\n?" + re.escape(T[8]))); b.do(f"{c}hello again", "hello again\n42 8390656\n")
    finally: b.m.stop()
with tempfile.TemporaryDirectory() as t, ThreadPoolExecutor(2) as p:
    for f in [p.submit(k, t, c) for k in (works, hostile) for c in "GC"]: f.result()
print("ok   all of guest/: the disk was what it must be after each command")
