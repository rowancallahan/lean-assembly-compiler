#!/usr/bin/env python3
"""Binary search the minimal work_len (in bytes) for which `nanorun_fine BIN IN OUT <n>B` succeeds (status 0),
given a lower bound known-OOM and upper bound known-OK.  Also returns the status observed at each probed value
for logging.  usage: bsearch.py NANORUN_FINE BIN IN lo hi"""
import subprocess, sys, os

def run(nanorun, b, i, n):
    out = f"/tmp/_bs_out_{os.getpid()}.bin"
    r = subprocess.run([nanorun, b, i, out, f"{n}B"], capture_output=True, text=True)
    status = None
    if "status " in r.stderr:
        try: status = int(r.stderr.split("status ", 1)[1].split(" ", 1)[0])
        except ValueError: pass
    return r.returncode, status

def main():
    nanorun, b, i, lo, hi = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
    rc_lo, st_lo = run(nanorun, b, i, lo)
    rc_hi, st_hi = run(nanorun, b, i, hi)
    print(f"lo={lo} rc={rc_lo} status={st_lo}; hi={hi} rc={rc_hi} status={st_hi}", file=sys.stderr)
    assert st_hi == 0, f"hi={hi} must already succeed, got rc={rc_hi} status={st_hi}"
    while hi - lo > 8:
        mid = ((lo + hi) // 2) // 8 * 8
        if mid == lo: mid = lo + 8
        rc, st = run(nanorun, b, i, mid)
        ok = (st == 0)
        print(f"probe {mid}: rc={rc} status={st} ok={ok}", file=sys.stderr)
        if ok: hi = mid
        else: lo = mid
    print(f"THRESHOLD: largest failing={lo} smallest succeeding={hi}")

if __name__ == "__main__":
    main()
