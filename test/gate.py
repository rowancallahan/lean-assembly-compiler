#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""gate.py OUTDIR NANO: does the gate of entry.S do what is assumed of it, and do the functions of the firmware that base.lean calls through it?
The machine of QEMU is stopped each time the base calls the gate, when the function begins, and when the gate comes back; registers, all 64 MiB of the window that are in use, the screen's memory and the disk are compared with the contract: what the function gets, and that nothing else than its result has changed. Needs start.py's things, built with MAIN=entry.S. UNPROVEN test glue."""
import os, re, sys, threading, time
O = os.path.abspath(sys.argv[1]); sys.path.insert(0, os.path.abspath(sys.argv[2]) + "/Testing/programs/drivers")
from vm import VM, keys
from gdb import Debugger
import subprocess; assert subprocess.run(["mcopy", "-i", O + "/small.img", "::/EFI/BOOT/BOOTX64.EFI", "-"], check=True, capture_output=True).stdout == open(O + "/small.efi", "rb").read(), "small.img holds another .efi: run qemu.py"
WINDOW, V, USED = 0x80000000, 0x83300000, 64 << 20
gdb = O + "/gate.sock"; os.path.exists(gdb) and os.remove(gdb); disk = open(O + "/small.img", "rb").read()
m = VM(O, ["-drive", "format=raw,file=" + O + "/small.img", "-chardev", "socket,path=" + gdb + ",server=on,wait=off,id=g", "-gdb", "chardev:g"]); d = Debugger(gdb); seen = {}; full = 0
u = lambda b, a, n=8: int.from_bytes(b[a:a + n], "little")
def real(a, n): f = m.d + "/mem"; m.do("pmemsave", val=a, size=n, filename=f); return bytearray(open(f, "rb").read())
def state():      # its tables; are interrupts on? Under ours the table for interrupts is empty, under the firmware's it is the firmware's
    global handlers; x = d.monitor("info registers"); idt = re.search(r"IDT=\s*(\w+) (\w+)", x); idt = int(idt[1], 16), int(idt[2], 16); c = int(re.search(r"CR3=(\w+)", x)[1], 16); f = int(re.search(r"RFL=(\w+)", x)[1], 16) >> 9 & 1
    if not f: assert idt == (0, 0), ("a table for interrupts under our tables", idt)
    else: handlers = handlers or idt; assert idt == handlers and idt[1], ("not the firmware's table for interrupts", idt)
    return c, f
handlers = None
def leaves(cr3):      # all pages that tables show, as Box.walk reads them: {address: (place, size, for writing, not for executing)}; and where the tables lie
    out, at = {}, set()
    def go(t, l, va, w, x):
        at.add(t); b = real(t, 4096)
        for i in range(512):
            e = u(b, 8 * i); a = va + (i << 12 + 9 * l)
            if not e & 1: continue
            if l == 0 or l < 3 and e & 128: out[a - (a >> 47 << 48)] = (e % 2 ** 52 >> 12 + 9 * l << 12 + 9 * l, 1 << 12 + 9 * l, w and e & 2 > 0, x or e >> 63); assert l == 0 or (e >> 13) % 2 ** (9 * l - 1) == 0
            else: assert not e & 128; go(e % 2 ** 52 >> 12 << 12, l - 1, a, w and e & 2 > 0, x or e >> 63)
    go(cr3 >> 12 << 12, 3, 0, True, 0); return out, at
def tables():      # the conditions of `prep_builds` (code/Start86.lean, `Fits`, `Voice`) and of `others_same`, in a real start; and what `Made` says of the tables
    g = real(gate, 128); theirs, tab, stack = u(g, 80), u(g, 88), u(g, 96); assert tab == gate - 0x3000 == ours; P = u(real(stack + 64, 8), 0); assert P % 4096 == 0 and P + 131587 * 4096 <= 1 << 31 and mem == (P + 0x1fffff) >> 21 << 21 and tab == mem + 0x20000000, (hex(P), hex(mem))
    away = lambda a, n: a + n <= P or P + 131587 * 4096 <= a
    old, at = leaves(theirs); new, _ = leaves(ours); assert theirs >> 12 << 12 in at and all(away(a, 4096) and a < 1 << 52 for a in at), "tables of the firmware in the new memory"
    out = u(real(system + 64, 8), 0); assert all(away(*x) for x in [(stack + 64, 8), (boot + 352, 8), (system + 64, 8), (out + 8, 8), (boot + 40, 8), (system + 96, 8)]) and u(real(system + 96, 8), 0) == boot
    giga = {a: x for a, x in new.items() if a >> 30 == 2}; assert giga == {0x80000000 + (i << 21): (mem + (i << 21), 1 << 21, True, 0) for i in range(256)}, "the window"
    rest = {a: x for a, x in new.items() if a >> 30 != 2}; assert rest.keys() == {a for a in old if a >> 30 != 2} and all(rest[a][:2] == old[a][:2] and rest[a][2] >= old[a][2] and rest[a][3] <= old[a][3] for a in rest), "elsewhere"
    assert any(a <= gate < a + x[1] and x[0] == a and not x[3] for a, x in old.items()), "the gate is not at the same place under both"
    return len(old), len(at)
def to(a): d.ok(b"Z1,%x,1" % a); d.go(); r = d.regs(); assert r[16] == a, (hex(a), hex(r[16])); d.ok(b"z1,%x,1" % a); return r
KEYS = "cat ok.txt\nfind | sort\n "
def press(n):      # QEMU throws away a key that is sent while its debugger has stopped the machine; so the last one is let go again first
    while not m.do("query-status")["running"]: time.sleep(.001)
    if n > 1: [m.down(k, False) for k in keys(KEYS[n - 2])]
    m.key(keys(KEYS[n - 1]))
try:
    d.ask(b"?"); to(WINDOW); image = open(O + "/gen/small/image", "rb").read(); assert d.read(WINDOW, 0x3000) == image[:0x3000]
    r = d.regs(); add, boot, gate, system, copy = r[12], r[4], r[14], r[13], r[5]; mem = WINDOW + add & (1 << 64) - 1; first = real(mem, USED)
    assert first[:len(image)] == image, "the image"
    table = bytes(real(boot, 376)); assert u(table, 352) == copy; ours, on = state(); assert not on; pages = tables()
    names = {copy: "CopyMem", u(table, 256): "SetWatchdogTimer", u(table, 312): "LocateHandleBuffer", u(table, 152): "HandleProtocol", u(table, 320): "LocateProtocol", u(table, 96): "WaitForEvent"}
    for k in range(9000):
        r = to(gate); f, a, back = r[0], (r[2], r[3], r[8], r[9], r[10]), r[15]      # rcx, rdx, r8, r9, r10
        w = real(V - WINDOW + mem, 0x3000); names[u(w, 56)] = "ReadKeyStroke"; name = names.get(f) or "ReadBlocks"; assert state() == (ours, 0); n = seen[name] = seen.get(name, 0) + 1
        if name == "ReadBlocks": assert f in [u(real(mem + V - WINDOW + 0x20000 + 32 * i, 32), 16) for i in range(u(w, 136))], "not one of the nine functions"
        draw = name == "CopyMem" and u(w, 112) and u(w, 112) <= a[0]; look = not draw or n % 97 < 3
        if draw: size = u(w, 120) * u(w, 128); fb = u(w, 112); assert a[0] + a[2] <= fb + size, "behind the screen"
        if look: before = real(mem, USED); screen = real(fb, size) if draw else None
        if look:
            e = to(f); theirs, on = state(); assert on and theirs != ours and (e[2], e[3], e[8], e[9]) == a[:4] and e[7] % 16 == 8, "the function starts as the firmware wants it"
            assert int.from_bytes(d.read(e[7] + 40, 8), "little") == a[4], "its fifth argument"
        if name == "WaitForEvent": threading.Timer(.3, press, [n]).start()      # one key each time the base waits for one
        e = to(back); assert e[15] == back
        if look:
            assert state() == (ours, 0); after = real(mem, USED); ok = e[0] == 0
            gives = {"CopyMem": [(a[0], a[2])], "SetWatchdogTimer": [], "LocateHandleBuffer": [(a[3], 8), (a[4], 8)], "HandleProtocol": [(a[2], 8)], "LocateProtocol": [(a[2], 8)], "WaitForEvent": [(a[2], 8)], "ReadKeyStroke": [(a[1], 4)], "ReadBlocks": [(a[4], a[3])]}[name]
            if draw: want = before[a[1] - mem:a[1] - mem + a[2]]; screen[a[0] - fb:a[0] - fb + a[2]] = want; assert real(fb, size) == screen, "a line of the screen, and nothing else"; gives = []
            for x, l in gives: assert mem <= x and x + l <= mem + USED; before[x - mem:x - mem + l] = after[x - mem:x - mem + l]
            assert before == after, (name, "the window has changed elsewhere", [hex(i) for i in range(0, USED, 4096) if before[i:i + 4096] != after[i:i + 4096]][:9])
            if name == "CopyMem" and not draw: assert real(a[1], a[2]) == after[a[0] - mem:a[0] - mem + a[2]], "it is no copy"
            if name == "ReadBlocks" and ok and len(disk) == (u(real(u(real(a[0], 16), 8), 32), 24) + 1) * 512: x = a[4] - mem; assert after[x:x + a[3]] == disk[a[2] * 512:a[2] * 512 + a[3]], "not what the disk holds"; full += 1
            assert ok or name in ("ReadKeyStroke", "ReadBlocks", "CopyMem", "SetWatchdogTimer"), name
        if name == "ReadKeyStroke": assert ok and after[a[1] - mem + 2] == ord(KEYS[n - 1].replace("\n", "\r")), "not the key"
        if name == "ReadKeyStroke" and n == len(KEYS): break
finally: m.stop()
assert full > 9 and len(seen) == 8, (full, seen)
print(f"ok   {sum(seen.values())} calls of the firmware, as the contract says: {seen}; {full} pieces of the disk compared; the tables show the window, and else what the firmware's show: {pages[0]} pages in {pages[1]} tables")
