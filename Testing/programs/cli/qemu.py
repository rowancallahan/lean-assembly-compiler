#!/usr/bin/env python3
"""qemu.py BINDIR [N] [TOOL ..]: the tools' RISC-V code (nano's direct output) and ARM code (GA_arm.bin, nano itself on ARM, compiling the same source) under QEMU, against the native program of build.sh:
the same output and the same exit status on N random inputs (fuzz.py's), and both compilers under QEMU make the code that build.sh made. Needs qemu-riscv64 / qemu-aarch64 (or -static) and the two gcc. The input block is what cli_x86.c, built with -DBLOCK, writes. UNPROVEN test glue."""
import multiprocessing, os, re, shutil, subprocess, sys, tempfile
import fuzz
H = os.path.dirname(os.path.abspath(__file__)); V = H + "/../../nano/v2self"; D = os.path.abspath(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 25
Q = {t: next(filter(None, map(shutil.which, (f"qemu-{t}", f"qemu-{t}-static")))) for t in ("riscv64", "aarch64")}; SH = {"riscv64": D + "/w/shim_rv", "aarch64": D + "/w/shim_arm"}
def run(t, code, i):
    p = subprocess.run([Q[t], SH[t], code], input=i, capture_output=True); m = re.search(rb"status (-?\d+)", p.stderr); assert m, (p.returncode, p.stderr[-300:]); return int(m[1]), p.stdout
def native(kind, empty, o):  # stdout and exit status from what the code wrote, as cli_x86.c does it
    assert kind in ("", "first", "last", "reason", "both"), kind
    if kind == "first": return o[1:], o[0]
    if kind == "last": return o[:-1], o[-1]
    if kind == "reason": assert o[-2] in (0, 1), o[-2:]; return (b"" if o[-2] else o[:-2]), o[-1]  # the reason goes to stderr
    if kind == "both": return o[:o[:-1].rindex(b"\0")], o[-1]  # stdout, a 0 byte, stderr, the status
    return o, 0 if o else int(empty or 0)
def tool(t):
    if fuzz.missing(t) or t == "uudecode" and not shutil.which("uuencode", path=fuzz.E["PATH"]): return f"{t}: SKIPPED, the real program that makes its inputs is not here"
    src = open(f"{D}/w/{t}.lean", "rb").read(); st, arm = run("aarch64", V + "/native_arm/GA_arm.bin", src); assert st == 0 and arm, (t, st)
    open(f"{D}/w/{t}.arm", "wb").write(arm); st, rv = run("riscv64", V + "/B2.bin", src); assert rv == open(f"{D}/w/{t}.rv", "rb").read(), t + ": the compiler on QEMU gives other code than on nanorun"
    subprocess.run(["cc", "-O2", "-DBLOCK", f'-DTABLE_FILE="{D}/w/{t}.inc"', H + "/cli_x86.c", "-o", f"{D}/w/{t}.block"], check=True)
    head = lambda k: (re.findall(rf"^-- {k}: (.*)", src.decode(), re.M) or [""])[0]
    fuzz.R.seed("q" + t); full = stopped = 0
    with tempfile.TemporaryDirectory() as d:
        for _ in range(N):
            a, fs, i = fuzz.T[t][0](); names = fuzz.files(d, fs)
            out, st = fuzz.sh([f"{D}/{t}"] + a + names, i)
            if t in fuzz.PIPED and st == (1 if t == "sed" else 2) and not out: stopped += 1; continue  # which arguments are files, if they are wrong, is known to the launcher only
            if t == "fold" and len(fs) > 1: stopped += 1; continue  # one run of the code for each file: more than one block
            p = subprocess.run([f"{D}/w/{t}.block"] + a + names, input=i, capture_output=True, env=fuzz.E)
            if p.returncode: assert not p.stdout and not out, (t, a, p.returncode, p.stderr, out[:200]); stopped += 1; continue  # the launcher refuses
            block = p.stdout
            if st == 3 or len(out) > 2000000: stopped += 1; continue      # a full buffer; the two shims have smaller ones
            for q, c in (("riscv64", "rv"), ("aarch64", "arm")):
                s, o = run(q, f"{D}/w/{t}.{c}", block); assert s in (0, 1), (t, q, s, a)
                got = native(head("status"), head("empty"), o); assert got == (out, st), (t, q, a, block[:200], got[0][:200], got[1], out[:200], st)
            full += len(out) > 0
    return f"{t}: {N - stopped} inputs, {full} with output, RISC-V = ARM = x86-64; compiled on RISC-V and on ARM" + (f"; {stopped} not compared (too big, or refused)" if stopped else "")
if __name__ == "__main__":
    for t, p in (("rv", "riscv64"), ("arm", "aarch64")): subprocess.run([f"{p}-linux-gnu-gcc", "-O2", "-static", f"{V}/run/shim/shim_{t}.c", "-o", f"{D}/w/shim_{t}"], check=True)
    with multiprocessing.Pool(os.cpu_count()) as pool:
        for r in pool.imap(tool, sys.argv[3:] or fuzz.have): print(r, flush=True)
