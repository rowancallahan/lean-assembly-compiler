#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""entry.py OUTDIR LEANDIR NANO: the start on machines that differ from QEMU's usual one, after qemu.py (small.img). Each time the screen must come up, or `STOP: start`, and nothing else.
`before`: instructions put into entry.S, at its beginning or behind the line `at`: they leave the processor, or what is read from it, as another firmware could have left it. An NMI under our tables must end in a reset. UNPROVEN test glue."""
import os, re, shutil, subprocess, sys, tempfile, time
O = os.path.abspath(sys.argv[1]); H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.abspath(sys.argv[3]) + "/Testing/programs/drivers")
sys.path.insert(0, H); import vm
NANO = os.path.abspath(sys.argv[3])
real = subprocess.Popen
def machine(img, mem, cpu):
    def popen(a, **k): return real([cpu if x == "max" else x for x in a], **k)
    subprocess.Popen = popen
    try: return vm.VM(O, ["-drive", "format=raw,snapshot=on,file=" + img], mem)
    finally: subprocess.Popen = real
def regs(m): t = m.do("human-monitor-command", **{"command-line": "info registers"}); return {k: int(x[1], 16) for k in ("RIP", "CR3", "CR4") if (x := re.search(k + r"=(\w+)", t))}
sys.argv[3:] = ["0", "1", NANO]; import qemu; READER = qemu.Reader("small")
def look(m):      # our screen is up: every cell of the picture is one of ours, and it is not empty
    w, h, b = m.pixels(); r = READER.read(b) if (w, h) == (qemu.W, qemu.H) else None; return r is not None and any(r)
def case(name, before="", at="efi_main:\n", mem="2G", cpu="max", stop=False, after=lambda m: None):
    with tempfile.TemporaryDirectory() as d:
        img = O + "/small.img"
        if before:
            t = open(H + "/../start/entry.S").read(); assert t.count(at) == 1; open(d + "/e.S", "w").write(t.replace(at, at + before)); efi = d + "/e.efi"; img = d + "/img"; shutil.copy(O + "/small.img", img)
            subprocess.run(["x86_64-w64-mingw32-gcc", "-nostdlib", "-shared", "-Wl,--subsystem,10", "-Wl,--disable-auto-image-base", "-Wl,-e,efi_main", "-Wa,-I," + O + "/gen/small", d + "/e.S", "-o", efi], check=True); subprocess.run(["mcopy", "-o", "-i", img, efi, "::/EFI/BOOT/BOOTX64.EFI"], check=True)
        m = machine(img, mem, cpu); t0 = time.time()
        try:
            while True:
                said = "STOP: start" in m.said(); up = look(m)
                if said or up: break
                assert time.time() - t0 < 60, ("neither the screen nor STOP", name, m.said()[-300:]); time.sleep(.1)
            time.sleep(1); assert (said, look(m)) == ((True, False) if stop else (False, True)), ("wanted STOP" if stop else "wanted the screen", name, said, up); x = after(m) or ""
            print(f"ok   {name}: {'STOP: start' if stop else 'the screen'}{x}", flush=True)
        finally:
            if m.p.poll() is None: m.stop()
def pge(m): c = regs(m)["CR4"]; assert not c & 0x80, hex(c); return ", CR4.PGE is 0 now"
def nmi(m):      # the machine is stopped again and again until it is in the window; then a non-maskable interrupt: a reset, which ends QEMU here
    for k in range(4000):
        if k % 40 == 0: m.key(vm.keys("a")); m.key(vm.keys("\b"))
        m.do("stop"); r = regs(m)
        if 0x80000000 <= r["RIP"] < 0x84000000: break
        m.do("cont")
    else: assert False, "never in the window"
    try: m.do("inject-nmi"); m.do("cont"); m.p.wait(10)
    except AssertionError: m.p.wait(10)      # it has ended already
    except subprocess.TimeoutExpired: assert False, "it goes on after an NMI"
    return ", and an NMI under our tables is a reset"
SET = "  mov rax, cr4\n  or rax, %d\n  mov cr4, rax\n"
assert subprocess.run(["mcopy", "-i", O + "/small.img", "::/EFI/BOOT/BOOTX64.EFI", "-"], check=True, capture_output=True).stdout == open(O + "/small.efi", "rb").read(), "small.img holds another .efi: run qemu.py"
case("as it is", after=nmi)
case("a firmware with global pages (CR4.PGE)", SET % 0x80, after=pge)
case("a firmware with PCID", SET % 0x20000, stop=True)
CR4, CR3 = "  mov rbp, cr4\n", "  mov rdi, cr3\n"      # QEMU has none of these; so the number that was read is changed, not the processor
case("five levels of tables (as cr4 would say)", "  bts rbp, 12\n", CR4, stop=True)
case("CET (as cr4 would say)", "  bts rbp, 23\n", CR4, stop=True)
case("encrypted memory (as cr3 would say, bit 51)", "  bts rdi, 51\n", CR3, stop=True)
case("encrypted memory (as cr3 would say, bit 47)", "  bts rdi, 47\n", CR3, stop=True)
fake = lambda e: "  lea rdi, [rip + fake]\n  jmp over\n.balign 4096\nfake: .quad %#x\n.fill 511, 8, 0\nover:\n" % e
case("encrypted memory (as the first entry would say, bit 47)", fake(0x800000000003), CR3, stop=True)
case("encrypted memory (as the first entry would say, bit 51)", fake(0x8000000000003), CR3, stop=True)
case("an empty first entry", fake(0), CR3, stop=True)
assert subprocess.run(["x86_64-w64-mingw32-objdump", "-p", O + "/small.efi"], check=True, capture_output=True, text=True).stdout.count("NX_COMPAT") == 0, "it says that it needs no data to be executed"
case("a processor without AVX", cpu="max,-avx", stop=True)
case("a processor without XSAVE", cpu="max,-xsave", stop=True)
case("512 MiB of memory", mem="512M", stop=True)
case("768 MiB of memory", mem="768M")
case("3 GiB of memory", mem="3G")
