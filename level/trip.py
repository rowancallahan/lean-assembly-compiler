#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""trip.py OUT [image]: the bytes of way.S in QEMU without KVM, from the firmware on: `once`, `load`, `iretq`, four traps, `save`. Does the program lie on the stack as `Stopped` (Slice.lean) says, has each register of `Rights` the value of `Good`? Then an NMI, once in our code and once in ring 3: does the machine stop as Stop.lean says? Made in OUT/trip. `image`: only the image for rattle/way.py. TEST."""
import os, re, shutil, socket, struct, subprocess, sys, time
H = os.path.dirname(os.path.abspath(__file__)); O = os.path.abspath(sys.argv[1]) + "/trip"; os.makedirs(O + "/esp/EFI/BOOT", exist_ok=True); F = os.environ.get("OVMF", "/usr/share/OVMF"); sh = lambda *c: subprocess.run(c, check=True, cwd=O); BASE, S = 0x10000000, 0xAFE0
def bin_(n, at, *a): sh("as", *a, H + f"/{n}.S", "-o", n + ".o"); sh("ld", "-Ttext", hex(at), "-e", "0", "--oformat", "binary", n + ".o", "-o", n + ".bin"); return open(f"{O}/{n}.bin", "rb").read()
def run(where, wrong=None):      # wrong: (where in way.S the number lies, or None: in r14, which trip.S sets; the number)
    m = bytearray(bin_("min", BASE, "--defsym", "MARK=0")); w = bin_("way", BASE + 0x4000); t = bin_("trip", BASE + 0x10000, "--defsym", f"WHERE={where}", "--defsym", "idt=0x10001000")
    jmp = lambda a, b: b"\xE9" + struct.pack("<i", b - a - 5)
    def put(a, b): m[a:a + len(b)] = b
    m += bytes(0x12000 - len(m)); put(0x4000, w); put(0x10000, t); wrong and put(0x4000 + wrong[0] if wrong[0] else 0x10002 + t.index(b"\x49\xBE"), struct.pack("<Q", wrong[1])); put(0, jmp(0, 0x10000)); put(0x5017, jmp(0x5017, 0x10100))
    for g in range(0x808, 0x828, 8): m[g + 5] &= 0xFE      # the segments without their marks: the loop must set them
    regs = [0x0123456789ABCDEF * (i + 3) % 2 ** 64 for i in range(15)]; user, rsp, fl = 0x10200000, 0x103FF123, 0x240CD7      # the stack pointer is odd on purpose; the flags: ID AC and all of arithmetic, DF, not IF
    put(0x10000 + len(t), struct.pack("<22Q", *regs[::-1], 0, 0, user, 0x23, fl, rsp, 0x1B)); open(O + "/min.bin", "wb").write(m)
    u = bytearray(0x140); u[0:2] = b"\xCD\x80"; u[0x40:0x41] = b"\xF4"; u[0x80:0x8A] = b"\x48\xA1" + struct.pack("<Q", 0x20000000); u[0xC0:0xC2] = b"\xCD\x80"; u[0x100:0x102] = b"\xEB\xFE"; open(O + "/user.bin", "wb").write(u); open(O + "/cases.bin", "wb").write(bytes(64))
    if where == 3: return
    want = [(0x80, 0, user + 2, regs[0]), (13, 0, user + 0x40, regs[0]), (14, 4, user + 0x80, regs[0]), (0x80, 0, user + 0xC2, regs[0])]
    sh("x86_64-w64-mingw32-gcc", "-nostdlib", "-shared", "-Wl,--subsystem,10", "-Wl,-e,efi_main", "-Wa,-I," + O, H + "/load.S", "-o", O + "/esp/EFI/BOOT/BOOTX64.EFI"); shutil.copy(F + "/OVMF_VARS_4M.fd", O + "/vars.fd"); mon = O + "/mon"; os.path.exists(mon) and os.remove(mon)
    p = subprocess.Popen(["qemu-system-x86_64", "-machine", "q35", "-cpu", "max", "-m", "1G", "-display", "none", "-net", "none", "-no-reboot", "-monitor", f"unix:{mon},server=on,wait=off", "-drive", f"if=pflash,format=raw,readonly=on,file={F}/OVMF_CODE_4M.fd", "-drive", f"if=pflash,format=raw,file={O}/vars.fd", "-drive", f"format=raw,file=fat:rw:{O}/esp"])
    try:
        t0 = time.time()
        while not os.path.exists(mon): assert time.time() - t0 < 10; time.sleep(.05)
        s = socket.socket(socket.AF_UNIX); s.connect(mon); s.settimeout(30)
        def ask(c):
            if c: s.sendall(c.encode() + b"\n", socket.MSG_NOSIGNAL)
            r = b""
            while not r.endswith(b"(qemu) "): d = s.recv(65536); assert d, "QEMU has ended"; r += d
            return r.decode("latin1")
        ask("")
        while wrong and time.time() - t0 < 12 and "0x0000600d" not in ask("xp /1xw 0x10000400"): time.sleep(.3)
        if wrong and "0x0000600d" not in ask("xp /1xw 0x10000400"): return "lost"
        while "0x0000600d" not in ask("xp /1xw 0x10000400"): assert p.poll() is None, "the machine has reset itself"; assert time.time() - t0 < 60, "not done: " + ask("info registers")[:900]; time.sleep(.3)
        if wrong: ask(f"pmemsave 0x10600000 176 \"{O}/stopped\""); r = struct.unpack("<22Q", open(O + "/stopped", "rb").read()); return "goes" if r[15] == 0x80 and r[18] == 0x23 else f"{r[15]},{r[16]}"      # a fault comes to `save` and `look`, which note it; or there is none, and all goes on to the first `int 0x80`
        time.sleep(.3); mem = lambda n: (ask(f"pmemsave 0x10000000 0x12000 \"{O}/{n}\""), open(f"{O}/{n}", "rb").read())[1]
        a = mem("after"); ask(f"pmemsave 0x10600000 {4 * 176} \"{O}/stopped\""); r = open(O + "/stopped", "rb").read(); i = ask("info registers"); ask("nmi"); time.sleep(.5); i2 = ask("info registers"); a2 = mem("after2")
    finally: p.kill(); p.wait()
    for i_, (n, code, rip, rax) in enumerate(want):
        got = struct.unpack("<22Q", r[176 * i_:176 * i_ + 176]); f = got[19] & ~0x10000; assert got[:19] + (f,) + got[20:] == (*regs[::-1], n, code, rip, 0x23, fl, rsp, 0x1B), (i_, [hex(x) for x in got])      # RF, bit 16: the processor sets it at faults
    word = lambda b, x: struct.unpack_from("<Q", b, x)[0]; reg = lambda t, n: int(re.search(n + r"\s*=\s*([0-9a-f]+)", t)[1], 16)
    for x in range(0x6000, 0xA000, 8): e = word(m, x); assert word(a, x) == (e | 0x60 if e else 0), hex(x)
    for x in range(0x808, 0x828, 8): assert word(a, x) == word(m, x) | 1 << 40, hex(x)
    assert word(a, 0x828) == word(m, 0x828) | 1 << 41, "the task state is not marked as busy"
    for n, v in dict(CR0=0x80010033, CR3=BASE + 0x6000, CR4=0x340624, EFER=0xD00, DR7=0x400).items(): assert reg(i, n) == v, (n, hex(reg(i, n)))
    for n, b, l in (("GDT", BASE + 0x800, 55), ("IDT", BASE + 0x1000, 4095)): g = re.search(n + r"=\s+([0-9a-f]+) ([0-9a-f]+)", i); assert (int(g[1], 16), int(g[2], 16)) == (b, l), n
    g = re.search(r"TR =0028 ([0-9a-f]+) ([0-9a-f]+)", i); assert (int(g[1], 16), int(g[2], 16)) == (BASE + 0xA00, 103); assert "LDT=0000" in i
    for n in ("DS ", "ES ", "FS ", "GS "): assert re.search(n + r"=001b 0000000000000000", i), n
    # the NMI
    assert ("CPL=3" if where else "CPL=0") in i and "HLT=0" in i, i[:900]
    assert reg(i2, "RIP") in (BASE + 0x4020, BASE + 0x4021) and "HLT=1" in i2 and "CPL=0" in i2, i2[:900]; top = S if where else S - 176; assert reg(i2, "RSP") == BASE + top - 40
    assert [x for x in range(0x12000) if a[x] != a2[x] and not top - 40 <= x < top] == []; assert word(a2, top - 32) == (0x23 if where else 8) and word(a2, top - 40) == reg(i, "RIP")
if sys.argv[2:] == ["image"]: run(3); sys.exit()
run(0); run(1)
place = dict(efer=0x1136, cr4=0x1162, cr0=0x116F, guards=None, ltr=0x1190, dr7=0x11AA); shutil.copy(H + "/Level.lean", O); shutil.copy(H + "/values.lean", O); env = {**os.environ, "LEAN_PATH": O}
subprocess.run(["lean", "-o", "Level.olean", "Level.lean"], check=True, cwd=O, env=env); L = [l.split() for l in subprocess.run(["lean", "--run", "values.lean"], check=True, cwd=O, env=env, capture_output=True, text=True).stdout.splitlines()]; assert len(L) == 36
def tried(*wrong):
    try: return run(2, wrong)
    except (BrokenPipeError, ConnectionResetError): return "lost"      # the machine has reset itself: a trap has found no way
seen = [(n, hex(int(x)), a, tried(place[n], int(x))) for n, x, a in L if a != "unsaid"]; bad = [x for x in seen if x[2] != x[3]]; 
# here Level.lean (from the manual) says fault, and QEMU 8 does not look: it goes on, or is lost. None of them is a value of ours
LAX = [("cr0", "0x80010034"), ("cr0", "0x10035"), ("cr0", "0x10034"), ("cr0", "0xa0010035"), ("cr0", "0x180010035"), ("cr4", "0x4"), ("cr4", "0x100000024"), ("guards", "0x340604"), ("efer", "0xc00"), ("ltr", "0x0"), ("ltr", "0x3")]
assert [x[:2] for x in bad] == LAX and all(x[2] == "13,0" for x in bad), bad; print(f"ok {len(seen)} values for cr0, cr4, EFER, ltr, dr7: {len(seen) - len(bad)} times QEMU does what Level.lean says; {len(bad)} wrong values it lets pass, Level.lean does not")
print("ok way.S in QEMU, from the firmware on: the registers of `Rights` and the marks are as `Good` says; a program came back from 4 traps (int 0x80, 13, 14, int 0x80) with all its registers, and lay on the stack as `Stopped` says; an NMI in ring 0 and one in ring 3 stopped the machine at piece 2, and only the 40 bytes below rsp have changed")
