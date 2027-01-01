#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""run.py OUTDIR: min.S in QEMU without KVM, on many frames for `iretq` and many gates, good ones and bad ones; then compare.lean says whether Level.lean has foreseen each result. Needs qemu-system-x86, ovmf, gcc, x86_64-w64-mingw32-gcc, lean. TEST."""
import os, shutil, subprocess, struct, sys, time, socket, itertools
H = os.path.dirname(os.path.abspath(__file__)); O = os.path.abspath(sys.argv[1]); os.makedirs(O + "/esp/EFI/BOOT", exist_ok=True); F = os.environ.get("OVMF", "/usr/share/OVMF")
sh = lambda *c: subprocess.run(c, check=True, cwd=O)
U, TOP = 0x10200000, 0x103FF000; INT = lambda n: U + 16 * n
asm = """ud2|hlt|cli|sti|int3|int1|syscall|sysenter|lgdt [rsp]|lidt [rsp]|sgdt [rsp]; ud2|sidt [rsp]; ud2|str eax; ud2|sldt eax; ud2|smsw eax; ud2|ltr ax|lldt ax|mov rax, cr0|mov rax, cr3|mov cr3, rax|mov rax, cr4|mov cr4, rax|mov cr0, rax|clts|invd|wbinvd|invlpg [rsp]|rdmsr|wrmsr|xsetbv|swapgs|rdtsc|rdpmc|mov rax, dr7|mov dr7, rax|mov dr0, rax
in al, 0x20|out 0x20, al|mov dx, 0xCF8; out dx, eax|xor eax, eax; mov ss, eax; ud2|mov eax, 0x1B; mov ss, eax; ud2|mov eax, 0x10; mov ds, eax|mov eax, 0x13; mov ds, eax|xor eax, eax; mov ds, eax; ud2|mov eax, 0x23; mov ds, eax; ud2|mov eax, 0x28; mov ds, eax|mov eax, 0x10; mov ss, eax
push 0x202; popfq; ud2|push 0x3202; popfq; ud2|push 0; popfq; ud2|push 0x4002; popfq; ud2|push 0x240002; popfq; ud2|push -1; popfq; ud2|std; ud2|pushfq; or qword ptr [rsp], 0x4000; popfq; iretq|xor eax, eax; div eax|mov eax, [0x10000000]|mov [0x10000000], eax|mov eax, [0x10000800]|mov eax, [0x20000000]|mov rax, 0x800000000000; mov eax, [rax]|mov rax, 0x10000000; jmp rax|mov rax, 0x10004000; jmp rax|mov rax, 0x800000000000; jmp rax
wrfsbase rax|rdfsbase rax|xgetbv|fld1|movaps xmm0, xmm1|vaddps ymm0, ymm1, ymm2|paddb mm0, mm1|fxsave [rsp-1024]|xsave [rsp-1024]|vmcall|vmrun|getsec|enclu|xbegin 1f; 1: ud2|.byte 0xF0, 0x89, 0xC0|nop""".replace("\n", "|").split("|")
far = [f"{r} 0x{s | l:x}; lea rax, [rip + 1f]; push rax; {q}; 1: ud2" for r, q in (("push", "retfq"),) for s in range(0, 0xA8, 8) for l in (0, 3)]
ret = [f"mov rcx, rsp; push 0x{s}; push rcx; push 0x{f:x}; push 0x{c:x}; lea rax, [rip + 1f]; push rax; iretq; 1: ud2" for c, s, f in [(0x23, "1b", 0x202), (0x23, "1b", 0x3202), (8, "10", 2), (0xB, "13", 2), (0x20, "18", 2), (0x23, "18", 2), (0x53, "1b", 2), (0x5B, "1b", 2), (0x78, "70", 2), (0x23, "1b", 0x23202)]]
# far call / far jmp, indirect (FF /3, FF /5), and iretq run BY ring 3 itself: asked by the coordinator after A's SMAP finding.
# The selectors are the same 92 as A's step 3 (level/x86list/step3/gen_selectors.py): every GDT line (here 0 to 0x98, step 8) x TI 0/1 x RPL 0-3, two past the end, 20 random far beyond.
import random as _random
_gsel = [8 * i + (4 * ti) + rpl for i in range(0, 0x98 // 8 + 1, 1) for ti in (0, 1) for rpl in range(4)]
_gsel += [8 * i + (4 * ti) + rpl for i in (0x98 // 8 + 1, 0x98 // 8 + 2) for ti in (0, 1) for rpl in range(4)]
_rng = _random.Random("step3-selectors-level")
_gsel += [(_rng.randrange(0x98 // 8 + 3, 8192) << 3) | (_rng.randrange(2) << 2) | _rng.randrange(4) for _ in range(20)]
_SCRATCH = U + 0x78000          # unused, flat-mapped, writable; reused by each case in turn (they run one at a time)
_LAND = U + 0x1000              # codes[0] is "ud2": a valid, mapped landing pad
_FAROFF = 0x800000000000        # an address no table here maps: matches the "no addresses" convention already used above
def _farptr(sel, off, call):
    lo, hi = off & 0xFFFFFFFF, (off >> 32) & 0xFFFFFFFF
    byte3 = 0x18 if call else 0x28      # ModRM for [rax]: reg=3 (call far) or reg=5 (jmp far), rm=0 (rax)
    return (f"mov rax, 0x{_SCRATCH:x}; mov dword ptr [rax], 0x{lo:x}; mov dword ptr [rax + 4], 0x{hi:x}; "
            f"mov word ptr [rax + 8], 0x{sel:x}; .byte 0x48, 0xFF, 0x{byte3:x}; ud2")
farjc = [_farptr(s, off, True) for s in _gsel for off in (_LAND, _FAROFF)]
farjj = [_farptr(s, off, False) for s in _gsel for off in (_LAND, _FAROFF)]
# iretq, run directly by ring 3 (not by min.S's own trap path): a handful of crafted frames, RPL and DPL chosen to
# probe the "return may not raise privilege" rule by hand, rather than all 92 selectors (iretq's own legality turns
# on RPL/DPL of cs and ss alone, not on limits or tables, so the interesting cases are few)
_iretq3 = [f"mov rax, 0x{TOP:x}; push 0x{ss:x}; push rax; push 0x{fl:x}; push 0x{cs:x}; lea rax, [rip + 1f]; push rax; iretq; 1: ud2"
           for cs, ss, fl in [(0x08, 0x10, 2), (0x0B, 0x10, 2), (0x0B, 0x13, 2), (0x23, 0x1B, 2), (0x28, 0x1B, 2), (0x00, 0x00, 2)]]
codes = asm + far + ret + farjc + farjj + _iretq3
def write(name, b): open(O + "/" + name, "wb").write(b)
write("u.s", (".intel_syntax noprefix\n.code64\n" + "".join(f".org {0x1000 + 64 * i}\n{c}\n" for i, c in enumerate(codes))).encode()); sh("as", "u.s", "-o", "u.o"); sh("ld", "-Ttext", hex(U), "-e", "0", "--oformat", "binary", "u.o", "-o", "u.bin")
u = bytearray(open(O + "/u.bin", "rb").read()); u[:0x1000] = b"".join(bytes([0xCD, n]) + b"\x0F\x0B" + bytes(12) for n in range(256)); 
# real faults, each at the first instruction at 0x80000 + 64 * number: 1 (behind a `nop`, with TF), 6, 7, 13, 14. The gates of 1, 6 and 7 are bad ones: their delivery fails, and no program has asked for them
real = {1: b"\x90", 6: b"\x0F\x0B", 7: b"\xD9\xE8", 13: b"\xF4", 14: b"\xA1" + struct.pack("<Q", 0x20000000)}
u += bytes(0x80000 + 64 * 16 - len(u))
# loading ds, es, fs, gs: `mov eax, sel; mov seg, eax; int 0x80` at 0x90000 + 0x4000 * (which) + 64 * (number of the selector), in ring 3, 0, 1 and 2
u += bytes(0xA0000 - len(u)); loads = [8 * i + l for i in range(22) for l in range(4)] + [4, 7, 0x24, 0x27]; which = {0: b"\x8E\xD8", 1: b"\x8E\xC0", 2: b"\x8E\xE0", 3: b"\x8E\xE8"}
for w, b in which.items():
    for i, x in enumerate(loads): a = 0x90000 + 0x4000 * w + 64 * i; c = b"\xB8" + struct.pack("<I", x | 0xABCD0000) + b + b"\xCD\x80"; u[a:a + len(c)] = c
for n, b in real.items(): u[0x80000 + 64 * n:0x80000 + 64 * n + len(b)] = b
write("user.bin", bytes(u))
good = (INT(0x80), 0x23, 0x202, TOP, 0x1B, 2); cases = [good]
sel = [8 * i + l for i in range(22) for l in range(4)]      # the last one lies behind the end of the table
cases += [(INT(0x80), c, 0x202, TOP, s, 2) for c in sel for s in sel] + [(INT(0x80), c, 2, TOP, 0x1B, 2) for c in (4, 7, 0x24, 0x27)] + [(INT(0x80), 0x23, 2, TOP, s, 2) for s in (0x1C, 0x1F)]
cases += [(INT(0x80), c | 0xABCD0000, 2, TOP, s | 0x12340000, 2) for c, s in ((0x23, 0x1B), (8, 0x10))]                        # only 16 bits count
for c, s in ((0x23, 0x1B), (8, 0x10), (0x79, 0x71), (0x82, 0x8A)):
    cases += [(INT(0x80), c, 1 << b, TOP, s, 2) for b in range(64) if b != 8] + [(INT(0x80), c, 0xFFFFFFFFFFFFFEFF, TOP, s, 2), (INT(0x80), c, 0, TOP, s, 2)]      # each flag; not TF
    cases += [(INT(0x80), c, 2, r, s, 2) for r in ((0, 1, 7, TOP + 1, 0x800000000000, 0xFFFF7FFFFFFFFFFF, 2 ** 64 - 1) if c != 8 else (TOP + 1, TOP + 7, TOP + 8))]     # any stack pointer; in ring 0 it is used
    cases += [(r, c, 2, TOP, s, 2) for r in (0x800000000000, 0xFFFF7FFFFFFFFFFF, 2 ** 63)]                                      # no addresses
    cases += [(INT(n), c, 0x202, TOP, s, 2) for n in range(256) if c != 8 or n not in (8, 10, 11, 12, 13, 14, 17, 21, 29, 30)]                                             # every gate; from ring 0 not those where min.S expects an error code, which `int n` does not bring
cases += [(INT(0x80), 0x23, 2, TOP, 0x1B, f) for f in (0x4002, 0x4ED7, 0x240002, 0xCD7, 0x3002)]                                # what our own flags were before
cases += [(U + 0x1000 + 64 * i, 0x23, f, TOP, 0x1B, 2) for i in range(len(codes)) for f in (2, 0x202)]
cases += [(U + 0x80000 + 64 * n, c, f | (0x100 if n == 1 else 0), TOP, t, 2) for n in real for c, t in ((0x23, 0x1B), (0x79, 0x71), (0x82, 0x8A)) for f in (2, 0x202, 0xCD7)]
cases += [(U + 0x90000 + 0x4000 * w + 64 * i, c, 2, TOP, t, 2) for w in which for i in range(len(loads)) for c, t in ((0x23, 0x1B), (8, 0x10), (0x79, 0x71), (0x82, 0x8A))]
write("cases.bin", struct.pack("<8Q", len(cases), *[0] * 7) + b"".join(struct.pack("<6Q", *c) for c in cases)); assert len(cases) * 80 < 6 << 20 and len(cases) * 48 < (2 << 20) - 64
def boot(mark):
    sh("as", "--defsym", f"MARK={mark}", H + "/min.S", "-o", "min.o"); sh("ld", "-Ttext", "0x10000000", "-e", "0", "--oformat", "binary", "min.o", "-o", "min.bin")
    sh("x86_64-w64-mingw32-gcc", "-nostdlib", "-shared", "-Wl,--subsystem,10", "-Wl,-e,efi_main", "-Wa,-I," + O, H + "/load.S", "-o", O + "/esp/EFI/BOOT/BOOTX64.EFI")
    shutil.copy(F + "/OVMF_VARS_4M.fd", O + "/vars.fd"); mon = O + "/mon"; os.path.exists(mon) and os.remove(mon)
    p = subprocess.Popen(["qemu-system-x86_64", "-machine", "q35", "-cpu", os.environ.get("CPU", "max"), "-m", "1G", "-display", "none", "-net", "none", "-no-reboot", "-monitor", f"unix:{mon},server=on,wait=off", "-drive", f"if=pflash,format=raw,readonly=on,file={F}/OVMF_CODE_4M.fd", "-drive", f"if=pflash,format=raw,file={O}/vars.fd", "-drive", f"format=raw,file=fat:rw:{O}/esp"])
    try:
        t = time.time()
        while not os.path.exists(mon): assert time.time() - t < 10; time.sleep(.05)
        s = socket.socket(socket.AF_UNIX); s.connect(mon); s.settimeout(30)
        def ask(c):
            if c: s.sendall(c.encode() + b"\n")
            r = b""
            while not r.endswith(b"(qemu) "): d = s.recv(65536); assert d, "QEMU has ended"; r += d
            return r.decode("latin1")
        ask("")      # its greeting
        while "0x0000600d" not in ask("xp /1xw 0x10000400"): assert p.poll() is None, "a triple fault: the machine has reset itself"; assert time.time() - t < 120, "not done: case " + ask("xp /1xg 0x%x" % (0x10000000 + int(subprocess.check_output("nm min.o | sed -n 's/ t index//p'", shell=True, cwd=O), 16))); time.sleep(.3)
        ask(f"pmemsave 0x10000000 0x200000 \"{O}/memory\""); ask(f"pmemsave 0x10600000 {80 * len(cases)} \"{O}/results\"")
        assert os.path.getsize(O + "/memory") == 0x200000 and os.path.getsize(O + "/results") == 80 * len(cases)
    finally: p.kill(); p.wait()
    read = lambda f: open(O + "/" + f, "rb").read()
    return read("min.bin"), read("memory"), read("results")
# What the processor has written into the tables by itself: "accessed" (0x20) where it has used an entry, "dirty" (0x40) where it has written; and at the start `ltr` has marked the task as busy (2). The page of the cases is only read, the last two of the results are never touched.
# If the marks are there before (0x60), it writes nothing into the page tables; and all that a program can notice is the same
wrote = {0x6000: 0x20, 0x7000: 0x20, 0x8400: 0x60, 0x8408: 0x60, 0x8410: 0x20, 0x8418: 0x60}; first = None
for mark, by in ((0, wrote), (0x60, {})):
    old, new, got = boot(mark); by = {0x82D: 2, **by}
    diff = {i: old[i] ^ new[i] for i in range(0x800, 0x9000) if old[i] != new[i]}; assert diff == by, (mark, diff)
    assert first in (None, got); first = got
print("the processor has marked the page tables where they were not marked, and only there")
[shutil.copy(H + "/" + f, O) for f in ("Level.lean", "compare.lean")]; os.environ["LEAN_PATH"] = O      # as a program: in Lean's interpreter it takes an hour
sh("lean", "-o", "Level.olean", "-c", "Level.c", "Level.lean"); sh("lean", "-c", "compare.c", "compare.lean"); sh("leanc", "-O2", "-o", "compare", "Level.c", "compare.c"); sys.exit(subprocess.run(["./compare", "memory", "cases.bin", "results"], cwd=O).returncode)
