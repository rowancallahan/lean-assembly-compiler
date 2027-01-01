#!/usr/bin/env python3
"""run_status.py NANORUN B2BIN OUTDIR: the status-number axis (Testing/notes/NEW_FOR_PROGRAMS.md #5):
0 = right answer, -12 ENOMEM = too little work memory, -34 ERANGE = output longer than its block.  Uses
the exact `grow`/`bpush` idiom from NEW_FOR_PROGRAMS.md with randomized growth counts and a range of
runtime work_MB sizes, to provoke all three statuses on purpose, and checks: the 0 case's value is right,
no TRAP ever happens, and nano's own front end accepts the program (a constant it is allowed to refuse is
not this script's business).  UNPROVEN test glue, WEIRD round5."""
import os, random, subprocess, sys

RUNNER, B2, OUT = map(os.path.abspath, sys.argv[1:4])
os.makedirs(OUT, exist_ok=True)
rng = random.Random(77)

MEANING = {0: "ok", -12: "ENOMEM (too little work memory)", -105: "ENOBUFS (full list, GenArm only)", -34: "ERANGE (output too long)"}

results = []
crit = []
for i in range(40):
    n = rng.choice([10, 100, 1000, 20000, 200000, 2000000])
    # grow n ones, then output bsize(grow) as 8 little-endian-ish bytes via repeated `put` of byte slices
    # (keep it close to the documented idiom: put [] (bsize (grow n 1 bnew)))
    t = (
        f"def grow : Nat -> UInt64 -> Buf -> Buf\n"
        f"  | 0, a, o => o\n"
        f"  | k + 1, a, o => grow k a (bpush o a)\n"
        f"def m (x : List UInt8) : List UInt8 := put [] (bsize (grow {n} 1 bnew))\n"
    )
    base = f"{OUT}/grow_{i}"
    open(base + ".lean", "w").write(t)
    cp = subprocess.run([RUNNER, B2, base + ".lean", base + ".bin", "896"], capture_output=True, text=True)
    if cp.returncode != 0:
        results.append((i, n, "COMPILE", cp.returncode, cp.stderr.strip()))
        continue
    open(base + ".in", "wb").write(b"")
    for work_mb in [1, 4, 16, 64, 256, 896]:
        rp = subprocess.run([RUNNER, base + ".bin", base + ".in", base + f".out.{work_mb}", str(work_mb)], capture_output=True, text=True)
        stderr = rp.stderr.strip()
        if rp.returncode == 3:
            crit.append((i, n, work_mb, "TRAP", stderr))
            continue
        if rp.returncode == 0:
            got = tuple(open(base + f".out.{work_mb}", "rb").read())
            want = (n % 256,)
            ok = got == want
            if not ok:
                crit.append((i, n, work_mb, "WRONG VALUE status 0", f"want {want} got {got} | {stderr}"))
            results.append((i, n, work_mb, "status 0 " + ("OK" if ok else "WRONG"), stderr))
        else:
            results.append((i, n, work_mb, f"exit {rp.returncode}", stderr))

# a second family: deliberately blow the OUTPUT block (ERANGE), by writing many bytes of output while
# keeping work memory tiny so OUT_CAP (work_len/8) is small too.
for i in range(15):
    nbytes = rng.choice([50, 500, 5000])
    t = (
        f"def fill : Nat -> List UInt8 -> List UInt8\n"
        f"  | 0, o => o\n"
        f"  | k + 1, o => fill k (put o 7)\n"
        f"def m (x : List UInt8) : List UInt8 := fill {nbytes} []\n"
    )
    base = f"{OUT}/fillout_{i}"
    open(base + ".lean", "w").write(t)
    cp = subprocess.run([RUNNER, B2, base + ".lean", base + ".bin", "896"], capture_output=True, text=True)
    if cp.returncode != 0:
        results.append((f"fill{i}", nbytes, "COMPILE", cp.returncode, cp.stderr.strip()))
        continue
    open(base + ".in", "wb").write(b"")
    for work_mb in [1, 2, 4, 16, 896]:
        rp = subprocess.run([RUNNER, base + ".bin", base + ".in", base + f".out.{work_mb}", str(work_mb)], capture_output=True, text=True)
        stderr = rp.stderr.strip()
        if rp.returncode == 3:
            crit.append((f"fill{i}", nbytes, work_mb, "TRAP", stderr))
            continue
        if rp.returncode == 0:
            got = tuple(open(base + f".out.{work_mb}", "rb").read())
            want = (7,) * nbytes
            ok = got == want
            if not ok:
                crit.append((f"fill{i}", nbytes, work_mb, "WRONG VALUE status 0", f"want len {len(want)} got len {len(got)} | {stderr}"))
            results.append((f"fill{i}", nbytes, work_mb, "status 0 " + ("OK" if ok else "WRONG"), stderr))
        else:
            results.append((f"fill{i}", nbytes, work_mb, f"exit {rp.returncode}", stderr))

open(f"{OUT}/status_results.log", "w").write("\n".join(repr(r) for r in results))
print(f"status axis: {len(results)} (program, work_MB) trials; statuses seen: "
      + ", ".join(sorted({r[3].split()[0] if isinstance(r[3], str) else str(r[3]) for r in results})))
if crit:
    print("\nCRITICAL in status axis:")
    for c in crit:
        print(" ", c)
    open(f"{OUT}/STATUS_CRITICAL.log", "w").write("\n".join(repr(c) for c in crit))
    sys.exit(1)
print("no critical findings in the status axis (no trap, no wrong value on status 0)")
