#!/usr/bin/env python3
"""test.py OUTDIR [OVMF]: starts OUTDIR/disk in QEMU (UEFI, no operating system), types commands on the serial line and compares what comes back with the same tools under Linux (OUTDIR/tools).
Needs qemu-system-x86 and ovmf. UNPROVEN test glue."""
import os, re, shutil, subprocess, sys, time
O = os.path.abspath(sys.argv[1]); F = sys.argv[2] if len(sys.argv) > 2 else "/usr/share/OVMF"
A = "hello foo\nhello foo\nbar\nbar\nfoobar\nThe last line\n"; open(f"{O}/disk/a.txt", "w").write(A); open(f"{O}/disk/big.txt", "w").write("".join(f"line {i} of many\n" for i in range(50000)))
shutil.copy(f"{F}/OVMF_VARS_4M.fd", f"{O}/vars.fd")
C = ["echo no operating system here", "cat < a.txt", "upper < a.txt", "grep foo < a.txt", "grep zzz < a.txt", "glob 'h*o' < a.txt", "uniq < a.txt | lines", "headn 2 < a.txt", "head1 < a.txt", "tr1 o 0 < a.txt",
     "rot13 < a.txt | rot13", "bytesrev < a.txt | bytesrev", "rot13 < a.txt", "lines < big.txt", "grep 4999 < big.txt | headn 3", "echo a 'b  c' \"\" d | upper"]
p = subprocess.Popen(["qemu-system-x86_64", "-machine", "q35", "-cpu", os.environ.get("CPU", "max"), "-m", os.environ.get("MEM", "1G"), "-nographic", "-net", "none", "-no-reboot", "-drive", f"if=pflash,format=raw,readonly=on,file={F}/OVMF_CODE_4M.fd",
    "-drive", f"if=pflash,format=raw,file={O}/vars.fd", "-drive", f"format=raw,file=fat:rw:{O}/disk"] + (["-enable-kvm"] if os.access("/dev/kvm", os.W_OK) else []), stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
os.set_blocking(p.stdout.fileno(), False); clean = lambda b: re.sub(rb"\x1b\[[0-9;=?]*[A-Za-z]", b"", b).replace(b"\r", b"")
def until(sec=20):   # up to the next prompt
    b, t = b"", time.time()
    while not clean(b).endswith(b"\n# "):
        assert time.time() - t < sec and p.poll() is None, "no prompt: " + clean(b)[-1800:].decode(errors="replace"); b += p.stdout.read() or b""; time.sleep(.005)
        if b"Exception Type" in b: time.sleep(.3); sys.exit("CRASH: " + clean(b + (p.stdout.read() or b"")).decode(errors="replace")[:1500])
    return clean(b)[:-2]
try:
    t0 = time.time(); print(until().decode(errors="replace").strip().split("\n")[-1], f"[{time.time() - t0:.1f} s to the prompt]"); bad = 0
    for c in C:
        t0 = time.time(); p.stdin.write(c.encode() + b"\r"); p.stdin.flush(); got = until().split(b"\n", 1)[1]; dt = time.time() - t0
        sh = "PATH=" + O + "/tools:$PATH; cd " + O + "/disk; set -o pipefail; " + re.sub(r"(^|\| )(\w+)", lambda m: m[1] + O + "/tools/" + m[2], c); r = subprocess.run(["bash", "-c", sh], capture_output=True)
        want = r.stdout + (f"[status {r.returncode}]\n".encode() if r.returncode else b""); ok = got.rstrip(b"\n") == want.rstrip(b"\n"); bad += not ok
        print(("ok   " if ok else "BAD  ") + f"{c}  [{dt:.2f} s]" + ("" if ok else f"\n   got  {got[:300]!r}\n   want {want[:300]!r}"))
    p.stdin.write(b"off\r"); p.stdin.flush(); p.wait(20); print("switched off"); sys.exit(bad > 0)
finally: p.kill()
