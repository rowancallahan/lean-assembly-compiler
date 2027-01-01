#!/usr/bin/env python3
"""step2_sweep.py: STEP 2 (the main event) of WEIRD round six, binary layer: fine-grained (8-byte) OOM-vs-
overflow boundary sweeps for the real compiled RISC-V machine code (via nanorun_fine, a locally patched copy of
nanorun.c that accepts a literal byte count for the work budget instead of only whole MiB), and optionally the
same sweeps replayed through the real ARM64 translation (rv2arm) + qemu-aarch64 (via shim_arm_fine, a locally
patched copy of shim_arm.c with the same byte-literal work-budget option).  Everything is written to
step2_summary.json / step2.log so results survive even if the interactive session is interrupted.

Program shapes (all under step2/*.lean, already-compiled *.bin present in this directory from earlier manual
work; this script recompiles them fresh from the .lean sources to be self-contained):
  shapeB = arith-then-alloc (Nat overflow check executed BEFORE the list allocation, in source order)
  shapeC = alloc-then-arith (list allocation executed BEFORE the Nat overflow check, in source order)
  interA9 = interleaved loop, per-iteration order: acc-update (overflow check) THEN push (allocation)
  interB9 = interleaved loop, per-iteration order: push (allocation) THEN acc-update (overflow check)
  noovf_8 / noovf_9 = calibration programs (no overflow ever) used to find pure-allocation memory thresholds
  tmin = trivial baseline (no allocation, no arithmetic) used to find the pure-frame-entry memory threshold

in0.bin = input byte 0 (never overflows the relevant Nat expression); in1.bin = input byte 1 (always overflows it).
"""
import os, subprocess, sys, json, time

H = os.path.dirname(os.path.abspath(__file__))
os.chdir(H)
B2 = os.path.abspath("../../../v2self/B2.bin")
NANORUN = "./nanorun"
NANORUN_FINE = "./nanorun_fine"

def compile_src(name):
    src = f"step2/{name}.src"
    lean = f"step2/{name}.lean"
    if not os.path.exists(src):
        open(src, "w").write(open(lean).read())
    bin_ = f"step2/{name}.bin"
    r = subprocess.run([NANORUN, B2, src, bin_], capture_output=True, text=True)
    ok = os.path.exists(bin_) and os.path.getsize(bin_) > 0
    return ok, bin_, r.stderr

def run_rv(bin_, in_path, work_bytes):
    out = "/tmp/_step2_out.bin"
    r = subprocess.run([NANORUN_FINE, bin_, in_path, out, f"{work_bytes}B"], capture_output=True, text=True, timeout=30)
    status = None
    if "status " in r.stderr:
        try: status = int(r.stderr.split("status ", 1)[1].split(" ", 1)[0])
        except ValueError: pass
    data = open(out, "rb").read() if os.path.exists(out) else b""
    return r.returncode, status, data

def bsearch(bin_, in_path, lo, hi, step8=True):
    """Find largest failing (status != 0) and smallest succeeding (status == 0) work_bytes between lo and hi,
    to 8-byte granularity. Requires status==0 at hi."""
    rc, st, _ = run_rv(bin_, in_path, hi)
    assert st == 0, f"hi={hi} must succeed, got status={st}"
    while hi - lo > 8:
        mid = ((lo + hi) // 2) // 8 * 8
        if mid == lo: mid = lo + 8
        rc, st, _ = run_rv(bin_, in_path, mid)
        if st == 0: hi = mid
        else: lo = mid
    return lo, hi

def sweep_range(bin_, in_path, lo, hi, step=8):
    out = []
    v = lo
    while v <= hi:
        rc, st, _ = run_rv(bin_, in_path, v)
        out.append((v, st))
        v += step
    return out

def main():
    log = open("step2.log", "w")
    def P(*a):
        s = " ".join(str(x) for x in a); print(s); log.write(s + "\n"); log.flush()

    open("step2/in0.bin", "wb").write(bytes([0]))
    open("step2/in1.bin", "wb").write(bytes([1]))

    names = ["tmin", "shapeB", "shapeC", "noovf_8", "noovf_9", "interA9", "interB9"]
    bins = {}
    for n in names:
        ok, b, err = compile_src(n)
        P(f"compile {n}: ok={ok} bin={b}")
        assert ok, f"{n} failed to compile: {err}"
        bins[n] = b

    results = {}

    P("\n=== Baseline: tmin (trivial, no alloc, no arith) frame-entry floor ===")
    lo, hi = bsearch(bins["tmin"], "step2/in0.bin", 16, 1 << 20)
    P(f"tmin: largest_failing={lo} smallest_succeeding={hi}")
    results["tmin_floor"] = {"largest_failing": lo, "smallest_succeeding": hi}

    P("\n=== shapeB (arith-then-alloc): full-completion threshold at u=0 (no overflow) ===")
    lo, hi = bsearch(bins["shapeB"], "step2/in0.bin", 16, 1 << 20)
    P(f"shapeB u=0: largest_failing(OOM)={lo} smallest_succeeding(OK)={hi}")
    results["shapeB_u0"] = {"largest_failing": lo, "smallest_succeeding": hi}
    # verify the actual OK value is correct (2^64-1) at hi
    rc, st, data = run_rv(bins["shapeB"], "step2/in0.bin", hi)
    val = int.from_bytes(data[-8:], "little") if len(data) >= 8 else None
    P(f"shapeB u=0 @ {hi}: status={st} value(last 8 bytes)={val:#x} expect=0xffffffffffffffff match={val == (2**64 - 1)}")
    results["shapeB_u0_value_check"] = {"work_bytes": hi, "status": st, "value": val, "expected": 2**64 - 1, "match": val == (2**64 - 1)}

    P("\n=== shapeB u=1 (overflow-triggering input): status across the SAME region (expect -75 EVERYWHERE >= frame floor, since arith precedes alloc) ===")
    sw = sweep_range(bins["shapeB"], "step2/in1.bin", max(16, results["tmin_floor"]["smallest_succeeding"] - 200), results["shapeB_u0"]["smallest_succeeding"] + 200, step=8)
    bad = [(v, s) for v, s in sw if s != -75]
    P(f"shapeB u=1 sweep: {len(sw)} points checked, non(-75) points: {bad[:20]}")
    results["shapeB_u1_sweep"] = {"n_points": len(sw), "non_m75_count": len(bad), "non_m75_sample": bad[:20],
                                   "range": [sw[0][0], sw[-1][0]] if sw else None}

    P("\n=== shapeC (alloc-then-arith): full-completion threshold at u=0 (no overflow) ===")
    lo, hi = bsearch(bins["shapeC"], "step2/in0.bin", 16, 1 << 20)
    P(f"shapeC u=0: largest_failing(OOM)={lo} smallest_succeeding(OK)={hi}")
    results["shapeC_u0"] = {"largest_failing": lo, "smallest_succeeding": hi}
    rc, st, data = run_rv(bins["shapeC"], "step2/in0.bin", hi)
    val = int.from_bytes(data[-8:], "little") if len(data) >= 8 else None
    P(f"shapeC u=0 @ {hi}: status={st} value={val:#x} expect=0xffffffffffffffff match={val == (2**64 - 1)}")
    results["shapeC_u0_value_check"] = {"work_bytes": hi, "status": st, "value": val, "expected": 2**64 - 1, "match": val == (2**64 - 1)}

    P("\n=== shapeC u=1 (overflow-triggering input): THE KEY TEST -- alloc precedes arith, so expect status -12 (OOM) below the shapeC_u0 threshold, -75 ABOVE it, with the flip happening AT EXACTLY that threshold (no confusion) ===")
    lo0 = max(16, results["shapeC_u0"]["smallest_succeeding"] - 400)
    hi0 = results["shapeC_u0"]["smallest_succeeding"] + 400
    sw = sweep_range(bins["shapeC"], "step2/in1.bin", lo0, hi0, step=8)
    # find the transition point in this sweep
    flips = [(sw[i][0], sw[i][1], sw[i+1][0], sw[i+1][1]) for i in range(len(sw) - 1) if sw[i][1] != sw[i+1][1]]
    below_ok_threshold_wrong = [(v, s) for v, s in sw if v < results["shapeC_u0"]["smallest_succeeding"] and s != -12]
    at_or_above_wrong = [(v, s) for v, s in sw if v >= results["shapeC_u0"]["smallest_succeeding"] and s != -75]
    P(f"shapeC u=1 sweep: {len(sw)} points in [{lo0},{hi0}]. transitions: {flips}")
    P(f"  points below OK-threshold that are NOT -12 (would be a CONFUSED STOP / wrong status finding): {below_ok_threshold_wrong}")
    P(f"  points at/above OK-threshold that are NOT -75 (would be a CONFUSED STOP / wrong status finding): {at_or_above_wrong}")
    results["shapeC_u1_sweep"] = {"n_points": len(sw), "range": [lo0, hi0], "transitions": flips,
                                   "below_threshold_wrong": below_ok_threshold_wrong, "at_above_wrong": at_or_above_wrong,
                                   "CONFUSED_STOP_FOUND": bool(below_ok_threshold_wrong or at_or_above_wrong)}

    P("\n=== Calibration: noovf_8 (8 pushes, no overflow) and noovf_9 (9 pushes, triggers room8->room16 regrow) full-completion thresholds ===")
    lo8, hi8 = bsearch(bins["noovf_8"], "step2/in0.bin", 16, 1 << 20)
    lo9, hi9 = bsearch(bins["noovf_9"], "step2/in0.bin", 16, 1 << 20)
    P(f"noovf_8: largest_failing={lo8} smallest_succeeding={hi8}")
    P(f"noovf_9: largest_failing={lo9} smallest_succeeding={hi9}")
    results["noovf_8"] = {"largest_failing": lo8, "smallest_succeeding": hi8}
    results["noovf_9"] = {"largest_failing": lo9, "smallest_succeeding": hi9}

    P("\n=== interA9 (per-iteration: acc-check THEN push; overflow at iteration 9, which is also the room8->16 regrow push): sweep ===")
    sw = sweep_range(bins["interA9"], "step2/in0.bin", max(16, lo8 - 300), hi9 + 300, step=8)
    flips = [(sw[i][0], sw[i][1], sw[i+1][0], sw[i+1][1]) for i in range(len(sw) - 1) if sw[i][1] != sw[i+1][1]]
    non_oom_or_ovf = [(v, s) for v, s in sw if s not in (-12, -75)]
    P(f"interA9 sweep: {len(sw)} points, transitions: {flips}, unexpected statuses: {non_oom_or_ovf[:10]}")
    results["interA9_sweep"] = {"n_points": len(sw), "transitions": flips, "unexpected": non_oom_or_ovf[:10]}

    P("\n=== interB9 (per-iteration: push THEN acc-check; same overflow position, reversed per-iteration order): sweep ===")
    sw = sweep_range(bins["interB9"], "step2/in0.bin", max(16, lo8 - 300), hi9 + 300, step=8)
    flips = [(sw[i][0], sw[i][1], sw[i+1][0], sw[i+1][1]) for i in range(len(sw) - 1) if sw[i][1] != sw[i+1][1]]
    non_oom_or_ovf = [(v, s) for v, s in sw if s not in (-12, -75)]
    P(f"interB9 sweep: {len(sw)} points, transitions: {flips}, unexpected statuses: {non_oom_or_ovf[:10]}")
    results["interB9_sweep"] = {"n_points": len(sw), "transitions": flips, "unexpected": non_oom_or_ovf[:10]}

    P("\n=== Interpretation ===")
    P("interA9 should flip to -75 at a LOWER work budget than interB9 (acc-check happens before the room-growing push"
      " within the critical iteration, so interA9 never needs to actually afford that push once overflow already fired).")
    a_flip = results["interA9_sweep"]["transitions"]
    b_flip = results["interB9_sweep"]["transitions"]
    P(f"interA9 transition(s): {a_flip}")
    P(f"interB9 transition(s): {b_flip}")

    json.dump(results, open("step2_summary.json", "w"), indent=1, default=str)
    P("\nWrote step2_summary.json")

if __name__ == "__main__":
    main()
