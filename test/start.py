#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""start.py OUTDIR NANO: does boot.c, efi.c, or entry.S with base.lean, start the programs as nano's theorem wants it (`StartCorrect`, `LoaderMaps`; x86Mapping: rdi input, rsi its length, rdx work, rsp its end, r8 output, r15 return)?
The machine of QEMU is stopped at every start and every return of a program, by QEMU's own debugger, and its registers, memory and page tables are compared with each condition. Needs what qemu.py needs, and its small.img. UNPROVEN test glue."""
import glob, os, re, socket, sys, threading, time
O = os.path.abspath(sys.argv[1]); NANO = os.path.abspath(sys.argv[2]); sys.path.insert(0, NANO + "/Testing/programs/drivers")
from vm import VM, keys
from gdb import Debugger
import subprocess; assert subprocess.run(["mcopy", "-i", O + "/small.img", "::/EFI/BOOT/BOOTX64.EFI", "-"], check=True, capture_output=True).stdout == open(O + "/small.efi", "rb").read(), "small.img holds another .efi: run qemu.py"
RAM, END, OUTPUT, WORK = 0x80000000, 0xC0000000, 15 << 20, 33554807      # x86K; what `run` in boot.c allows; the bound in code/run.sh
IMAGE = O + "/gen/small/image"      # of base.lean
PLACES = [int.from_bytes(open(IMAGE, "rb").read()[0x2000 + 8 * k:0x2008 + 8 * k], "little") for k in range(17)] if os.path.exists(IMAGE) else [RAM + (k << 18) for k in range(17)]      # where programs may begin: base.lean's table says it; boot.c copies each to the first one, in efi.c each has its own
KEPT = (3, 7)      # rbx, rsp, as the debugger counts them
code = {os.path.basename(f)[:-4]: open(f, "rb").read() for f in glob.glob(O + "/w/*.x86") if not f.endswith("/jx86.x86")}
efi = open(O + "/small.efi", "rb").read(); need = {n for n, c in code.items() if n != "drive" or c in efi} - {"swap"}      # swap: only for a screen that wants red first
def press():      # each program once. One key at a time: the next when nothing has started for a while
    for x in "ls | sort | head | tail | grep a | wc\ncat ok.txt\nfind\necho a\n":
        while time.time() - last[0] < .3: time.sleep(.02)
        last[0] = time.time(); m.key(keys(x))
gdb = O + "/gdb.sock"; os.path.exists(gdb) and os.remove(gdb)
m = VM(O, ["-drive", "format=raw,file=" + O + "/small.img", "-chardev", "socket,path=" + gdb + ",server=on,wait=off,id=g", "-gdb", "chardev:g"]); seen = {}; last = [0]
try:
    d = Debugger(gdb); d.ask(b"?"); [d.ok(b"Z1,%x,1" % p) for p in PLACES]; d.go()
    for k in range(6000):
        r = d.regs(); rdi, rsi, rdx, rsp, r8, r15, pc = r[5], r[4], r[3], r[7], r[8], r[15], r[16]
        mem = d.read(pc, max(map(len, code.values()))); name = max((n for n, c in code.items() if mem.startswith(c)), key=lambda n: len(code[n])); c = len(code[name])      # codeLoaded
        blocks = [(rdi, rsi), (r8, OUTPUT), (rdx, rsp - rdx), (pc, c)]
        assert pc % 4 == 0 and r15 % 4 == 0 and rdx % 8 == 0, ("codeAligned, returnAligned, workAligned", hex(r15))
        assert RAM <= r15 and r15 + 4 <= END, ("returnInRam", hex(r15))
        assert all(RAM <= a and a + n <= END for a, n in blocks), "inRam"
        z = sorted([b for b in blocks if b[1]] + [(r15, 7)]); assert all(a + n <= b for (a, n), (b, _) in zip(z, z[1:])), "disjoint, returnOutsideCode"      # 7: the jump that lies there
        assert rsi <= 1 << 20, "inputSmall"; assert rsp - rdx >= WORK, "memory"
        maps = [(int(a, 16), int(b, 16), f) for a, b, f in re.findall(r"^([0-9a-f]+)-([0-9a-f]+) [0-9a-f]+ (\S+)", d.monitor("info mem"), re.M)]
        assert all(any(a <= x and x + n <= b and "w" in f for a, b, f in maps) for x, n in blocks), ("outputPresent, workPresent, LoaderMaps", maps[-3:])
        d.ok(b"z1,%x,1" % pc); d.ok(b"Z1,%x,1" % r15); d.go(); e = d.regs(); assert e[16] == r15, ("it does not end at the return address", hex(e[16]))
        assert all(e[i] == r[i] for i in KEPT) and e[5] in (0, 1) and e[4] <= OUTPUT, ("the end is not as the theorem says", name, e[5], e[4])
        d.ok(b"z1,%x,1" % r15); d.ok(b"Z1,%x,1" % pc); seen[name] = seen.get(name, 0) + 1
        if need <= set(seen): break
        last[0] = time.time()
        if name == "pixels" and seen[name] == 1: threading.Thread(target=press, daemon=True).start()      # not before: the firmware would lose the first key
        d.go()
finally: m.stop()
assert need <= set(seen), ("never started", need - set(seen))
print(f"ok   {sum(seen.values())} starts, each as StartCorrect and LoaderMaps want it: {seen}")
