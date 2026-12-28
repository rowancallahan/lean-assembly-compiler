#!/usr/bin/env python3
"""qemu.py BINDIR [N]: the tools' RISC-V code (nano's direct output) and ARM code (GA_arm.bin, nano itself on ARM, compiling the same source) under QEMU, against the native program of build.sh:
the same output and the same end on N random inputs (fuzz.py's). Needs qemu-riscv64 / qemu-aarch64 (or -static) and the two gcc. UNPROVEN test glue."""
import multiprocessing, os, re, shutil, subprocess, sys
import fuzz
H = os.path.dirname(os.path.abspath(__file__)); V = H + "/../../nano/v2self"; D = os.path.abspath(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 25
Q = {t: next(filter(None, map(shutil.which, (f"qemu-{t}", f"qemu-{t}-static")))) for t in ("riscv64", "aarch64")}; SH = {"riscv64": D + "/w/shim_rv", "aarch64": D + "/w/shim_arm"}
def run(t, code, i):
    p = subprocess.run([Q[t], SH[t], code], input=i, capture_output=True); m = re.search(rb"status (-?\d+)", p.stderr); assert m, p.stderr[-300:]; return int(m[1]), p.stdout
def tool(t):
    src = open(f"{H}/tools/{t}.lean", "rb").read(); st, arm = run("aarch64", V + "/native_arm/GA_arm.bin", src); assert st == 0 and arm, (t, st)
    open(f"{D}/w/{t}.arm", "wb").write(arm); st, rv = run("riscv64", V + "/B2.bin", src); assert rv == open(f"{D}/w/{t}.rv", "rb").read(), t + ": the compiler on QEMU gives other code than on nanorun"
    fuzz.R.seed("q" + t); args, _ = fuzz.T[t]; need = re.search(rb"^-- stdin: yes", src, re.M)
    for _ in range(N):
        i = fuzz.data() if need else b""; a = args(); block = b"".join(w.encode() + b"\0" for w in a) + i
        out = subprocess.run([f"{D}/{t}"] + a, input=i, capture_output=True).stdout
        for q, c in (("riscv64", "rv"), ("aarch64", "arm")): r = run(q, f"{D}/w/{t}.{c}", block); assert r[0] in (0, 1) and r[1] == out, (t, q, a, i[:200], r[1][:200], out[:200])
    return f"{t}: {N} inputs, RISC-V = ARM = x86-64; compiled on RISC-V and on ARM"
if __name__ == "__main__":
    for t, p, g in (("rv", "riscv64", "riscv64"), ("arm", "aarch64", "aarch64")): subprocess.run([f"{g}-linux-gnu-gcc", "-O2", "-static", f"{V}/run/shim/shim_{t}.c", "-o", f"{D}/w/shim_{t}"], check=True)
    with multiprocessing.Pool(os.cpu_count()) as pool:
        for r in pool.imap(tool, fuzz.T): print(r, flush=True)
