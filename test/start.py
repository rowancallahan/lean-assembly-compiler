#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""start.py OUTDIR NANO: does the base, base.lean behind entry.S, start the programs as nano's theorem wants it (`StartCorrect`, `LoaderMaps`; x86Mapping: rdi input, rsi its length, rdx work, rsp its end, r8 output, r15 return)?
The machine of QEMU is stopped at every start and every return of a program, by QEMU's own debugger, and its registers, memory and page tables are compared with each condition. Needs what qemu.py needs, and its small.img. UNPROVEN test glue."""
import glob, os, re, sys, time
O = os.path.abspath(sys.argv[1]); NANO = os.path.abspath(sys.argv[2]); sys.path.insert(0, NANO + "/Testing/programs/drivers")
from vm import VM, keys
from gdb import Debugger
import subprocess; assert subprocess.run(["mcopy", "-i", O + "/small.img", "::/EFI/BOOT/BOOTX64.EFI", "-"], check=True, capture_output=True).stdout == open(O + "/small.efi", "rb").read(), "small.img holds another .efi: run qemu.py"
RAM, END, OUTPUT, WORK = 0x80000000, 0xC0000000, 15 << 20, 33555255      # x86K; the room in base.lean; the bound in code/run.sh
IMAGE = O + "/gen/small/image"      # of base.lean
PLACES = [p for k in range(255) if (p := int.from_bytes(open(IMAGE, "rb").read()[0x2000 + 8 * k:0x2008 + 8 * k], "little"))]      # where programs begin: base.lean's table says it
KEPT = (3, 7)      # rbx, rsp, as the debugger counts them
code = {os.path.basename(f)[:-4]: open(f, "rb").read() for f in glob.glob(O + "/w/*.x86") if not f.endswith("/jx86.x86")}
need = set(code) - {"swap", "parse", "glob"}      # swap: only for a screen that wants red first; parse: not in the image yet
TYPED = "ls | sort | head | tail | grep a | hex | sha256sum | strings | wc\ncat ok.txt\nfind\necho a\ndu\nhelp\ncmp ok.txt ok.txt\necho a | asa | cksum | cut -b 1 | dd | expand | fold | iconv -f LATIN1 -t UTF-8 | nl | od | unexpand | uniq | uuencode a\nbasename a\ncal 1 1\ndirname a\nexpr 1\nfalse\ntest a\ntrue\n"      # each program once
V, START, QUIET = 0x83300000, 0x80000000, 30; sent, came, down, last = "", "", [], "nothing"
def go():
    """On to the next start or end of a program. The two functions of the firmware for keys are stopped at too, to count the keys: one is sent each time the base waits for one, while the machine runs.
    (QEMU throws away a key that is sent while its debugger has stopped the machine: until 2026-12-30 keys were sent by the clock, and now and then the test ended for a key that was never there.)"""
    global sent, came, down, last
    while True:
        d.send(b"c")
        if last == "WaitForEvent" and len(sent) < len(TYPED):
            while not m.do("query-status")["running"]: time.sleep(.001)
            [m.down(k, False) for k in down]; down = keys(TYPED[len(sent)]); sent += TYPED[len(sent)]; m.key(down)      # first the last one is let go again: the machine may have been stopped when that was sent
        try: a = d.answer(QUIET)
        except TimeoutError: raise AssertionError(where())
        assert a[:3] in (b"T05", b"S05"), a; r = d.regs(); pc = r[16]
        if pc not in KEY: last = "a program"; return
        last = KEY[pc]; d.ok(b"z1,%x,1" % pc)
        if last == "ReadKeyStroke":
            back = int.from_bytes(d.read(r[7], 8), "little"); d.ok(b"Z1,%x,1" % back); d.go(); r = d.regs(); assert r[16] == back; d.ok(b"z1,%x,1" % back)
            came += chr(real(V + 106 + add & (1 << 64) - 1, 1)[0]).replace("\r", "\n") if r[0] == 0 else "?"; assert came == sent, ("another key than the one that was sent", sent, came)
        else:
            while d.regs()[16] == pc: d.ask(b"s")      # now and then a step of QEMU does nothing, and the machine would stop here once more
        d.ok(b"Z1,%x,1" % pc)
def real(a, n): f = m.d + "/mem"; m.do("pmemsave", val=a, size=n, filename=f); return open(f, "rb").read()
def where():      # no program has started or ended for a long time: where is the machine, and is a key missing?
    x = [m.do("human-monitor-command", **{"command-line": "info registers"}) for _ in range(5) if not time.sleep(.2)]; pc = [int(re.search(r"RIP=(\w+)", y)[1], 16) for y in x]; tables = {int(re.search(r"CR3=(\w+)", y)[1], 16) == ours for y in x}
    return f"nothing for {QUIET} s. Last seen: {last}. The machine is in {'our code' if tables == {True} else 'the firmware' if tables == {False} else 'both'}, pc {[hex(p) for p in pc]}, halted: {['HLT=1' in y for y in x]}. {len(sent)} keys sent, {len(came)} came: {sent!r}, {came!r}. Starts: {seen}"
gdb = f"{O}/gdb{os.getpid()}.sock"
m = VM(O, ["-drive", "format=raw,snapshot=on,file=" + O + "/small.img", "-chardev", "socket,path=" + gdb + ",server=on,wait=off,id=g", "-gdb", "chardev:g"]); seen = {}; KEY = {}
try:
    d = Debugger(gdb); d.ask(b"?"); [d.ok(b"Z1,%x,1" % p) for p in PLACES]; go()
    add, boot = (int.from_bytes(d.read(V + k, 8), "little") for k in (16, 24)); ours = int(re.search(r"CR3=(\w+)", d.monitor("info registers"))[1], 16)
    KEY = {int.from_bytes(real(boot + 96, 8), "little"): "WaitForEvent", int.from_bytes(d.read(V + 56, 8), "little"): "ReadKeyStroke"}; assert len(KEY) == 2; [d.ok(b"Z1,%x,1" % p) for p in KEY]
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
        d.ok(b"z1,%x,1" % pc); d.ok(b"Z1,%x,1" % r15); go(); e = d.regs(); assert e[16] == r15, ("it does not end at the return address", hex(e[16]))
        assert all(e[i] == r[i] for i in KEPT) and e[5] in (0, 1) and e[4] <= OUTPUT, ("the end is not as the theorem says", name, e[5], e[4])
        d.ok(b"z1,%x,1" % r15); d.ok(b"Z1,%x,1" % pc); seen[name] = seen.get(name, 0) + 1
        if need <= set(seen): break
        go()
finally: m.stop()
assert need <= set(seen), ("never started", need - set(seen))
print(f"ok   {sum(seen.values())} starts, each as StartCorrect and LoaderMaps want it: {seen}; {len(came)} keys sent, all came")
