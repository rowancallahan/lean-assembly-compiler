#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""trip.py OUT: the bytes of way.S in QEMU without KVM: the marks, `load`, `iretq`, four traps, `save`. Does the program lie on the stack as `Stopped` (Slice.lean) says? After run.py OUT. TEST."""
import os, shutil, socket, struct, subprocess, sys, time
H = os.path.dirname(os.path.abspath(__file__)); O = os.path.abspath(sys.argv[1]); F = os.environ.get("OVMF", "/usr/share/OVMF"); sh = lambda *c: subprocess.run(c, check=True, cwd=O); BASE, S = 0x10000000, 0xAFE0
def bin_(n, at, *a): sh("as", *a, H + f"/{n}.S", "-o", n + ".o"); sh("ld", "-Ttext", hex(at), "-e", "0", "--oformat", "binary", n + ".o", "-o", n + ".bin"); return open(f"{O}/{n}.bin", "rb").read()
m = bytearray(bin_("min", BASE, "--defsym", "MARK=0")); w = bin_("way", BASE + 0x4000); t = bin_("trip", BASE + 0x10000); at = {l.split()[2]: int(l.split()[0], 16) for l in subprocess.check_output(["nm", O + "/min.o"], text=True).splitlines()}
jmp = lambda a, b: b"\xE9" + struct.pack("<i", b - a - 5)
def put(a, b): m[a:a + len(b)] = b
m += bytes(0x12000 - len(m)); put(0x4000, w); put(0x10000, t); put(at["next"], jmp(at["next"], 0x10000)); put(0x5017, jmp(0x5017, 0x10200)); put(0x5113, jmp(0x5113, 0x10100)); put(0x10000 + t.index(b"\xE9"), jmp(0x10000 + t.index(b"\xE9"), 0x5080))
for g in range(0x808, 0x828, 8): m[g + 5] &= 0xFE      # the segments without their marks: the loop must set them
regs = [0x0123456789ABCDEF * (i + 3) % 2 ** 64 for i in range(15)]; user, rsp, fl = 0x10200000, 0x103FF123, 0x240CD7      # the stack pointer is odd on purpose; the flags: ID AC and all of arithmetic, DF, not IF
put(0x10000 + len(t), struct.pack("<22Q", *regs[::-1], 0, 0, user, 0x23, fl, rsp, 0x1B)); open(O + "/min.bin", "wb").write(m)
u = bytearray(0x100); u[0:2] = b"\xCD\x80"; u[0x40:0x41] = b"\xF4"; u[0x80:0x8A] = b"\x48\xA1" + struct.pack("<Q", 0x20000000); u[0xC0:0xC2] = b"\xCD\x80"; open(O + "/user.bin", "wb").write(u); open(O + "/cases.bin", "wb").write(bytes(64))
want = [(0x80, 0, user + 2, regs[0]), (13, 0, user + 0x40, regs[0]), (14, 4, user + 0x80, regs[0]), (0x80, 0, user + 0xC2, regs[0])]
sh("x86_64-w64-mingw32-gcc", "-nostdlib", "-shared", "-Wl,--subsystem,10", "-Wl,-e,efi_main", "-Wa,-I," + O, H + "/load.S", "-o", O + "/esp/EFI/BOOT/BOOTX64.EFI"); shutil.copy(F + "/OVMF_VARS_4M.fd", O + "/vars.fd"); mon = O + "/mon"; os.path.exists(mon) and os.remove(mon)
p = subprocess.Popen(["qemu-system-x86_64", "-machine", "q35", "-cpu", "max", "-m", "1G", "-display", "none", "-net", "none", "-no-reboot", "-monitor", f"unix:{mon},server=on,wait=off", "-drive", f"if=pflash,format=raw,readonly=on,file={F}/OVMF_CODE_4M.fd", "-drive", f"if=pflash,format=raw,file={O}/vars.fd", "-drive", f"format=raw,file=fat:rw:{O}/esp"])
try:
    t0 = time.time()
    while not os.path.exists(mon): assert time.time() - t0 < 10; time.sleep(.05)
    s = socket.socket(socket.AF_UNIX); s.connect(mon); s.settimeout(30)
    def ask(c):
        if c: s.sendall(c.encode() + b"\n")
        r = b""
        while not r.endswith(b"(qemu) "): d = s.recv(65536); assert d, "QEMU has ended"; r += d
        return r.decode("latin1")
    ask("")
    while "0x0000600d" not in ask("xp /1xw 0x10000400"): assert p.poll() is None, "the machine has reset itself"; assert time.time() - t0 < 60, "not done: " + ask("info registers")[:900]; time.sleep(.3)
    ask(f"pmemsave 0x10000000 0x12000 \"{O}/after\""); ask(f"pmemsave 0x10600000 {4 * 176} \"{O}/stopped\"")
finally: p.kill(); p.wait()
a = open(O + "/after", "rb").read(); r = open(O + "/stopped", "rb").read()
for i, (n, code, rip, rax) in enumerate(want):
    got = struct.unpack("<22Q", r[176 * i:176 * i + 176]); f = got[19] & ~0x10000; assert got[:19] + (f,) + got[20:] == (*regs[::-1], n, code, rip, 0x23, fl, rsp, 0x1B), (i, [hex(x) for x in got])      # RF, bit 16: the processor sets it at faults
word = lambda b, x: struct.unpack_from("<Q", b, x)[0]
for x in range(0x6000, 0xA000, 8): e = word(m, x); assert word(a, x) == (e | 0x60 if e else 0), hex(x)
for x in range(0x808, 0x828, 8): assert word(a, x) == word(m, x) | 1 << 40, hex(x)
print("ok way.S in QEMU: the marks are set in the page tables and the segments; a program came back from 4 traps (int 0x80, 13, 14, int 0x80) with all its registers, and lay on the stack as Stopped says")
