#!/usr/bin/env python3
"""run_axes.py: STEP 1 of WEIRD round six (binary layer).  Generates programs from gens_full.py's AXES
(loop_accum, discard, branch, loopbound, mixed_conv -- copies of round6.py's rule-level generators, but with
full-precision expected values), actually COMPILES each one with the real self-hosted compiler B2.bin via
nanorun, and actually RUNS the resulting real RISC-V machine code via nanorun over a grid of single-byte inputs,
comparing the real machine's status/output against the Python (== Lean Nat) ground truth.

usage: run_axes.py B2.bin NANORUN OUTDIR SEED N_PER_AXIS
"""
import os, sys, subprocess, random, json, time

H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, H)
import gens_full as G

def compile_prog(nanorun, b2, src_path, bin_path):
    r = subprocess.run([nanorun, b2, src_path, bin_path], capture_output=True, text=True)
    ok = os.path.exists(bin_path) and os.path.getsize(bin_path) > 0
    return ok, r.returncode, r.stderr

def run_one(nanorun, bin_path, u, in_path, out_path, work_mb=None):
    args = [nanorun, bin_path, in_path, out_path] + ([str(work_mb)] if work_mb is not None else [])
    open(in_path, "wb").write(bytes([u]))
    r = subprocess.run(args, capture_output=True, text=True, timeout=30)
    stderr = r.stderr
    status = None
    if "status " in stderr:
        try:
            status = int(stderr.split("status ", 1)[1].split(" ", 1)[0])
        except ValueError:
            status = None
    out_bytes = open(out_path, "rb").read() if os.path.exists(out_path) else b""
    return r.returncode, status, out_bytes, stderr

def main():
    b2, nanorun, outdir, seed, n_per_axis = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
    os.makedirs(outdir, exist_ok=True)
    progdir = os.path.join(outdir, "progs"); os.makedirs(progdir, exist_ok=True)
    log = open(os.path.join(outdir, "axes_run.log"), "w")
    def P(*a):
        s = " ".join(str(x) for x in a); print(s); log.write(s + "\n"); log.flush()

    findings = []  # tier1/2/3
    oddities = []
    total_progs = 0; total_pairs = 0; axis_stats = {}
    t0 = time.time()
    for axname, genf in G.AXES.items():
        r = random.Random(f"{seed}/{axname}")
        stats = {"progs": 0, "compiled": 0, "refused": 0, "pairs": 0, "bad": 0}
        for i in range(n_per_axis):
            name, src, expect_big_at, expect_val = genf(r)
            total_progs += 1; stats["progs"] += 1
            tag = f"{axname}.{i}"
            src_path = os.path.join(progdir, f"{tag}.src")
            open(src_path, "w").write(src)
            bin_path = os.path.join(progdir, f"{tag}.bin")
            ok, rc, stderr = compile_prog(nanorun, b2, src_path, bin_path)
            if not ok:
                stats["refused"] += 1
                oddities.append({"axis": axname, "name": name, "event": "compile_refused", "rc": rc, "stderr": stderr[:300]})
                P(f"[{axname}.{i}] {name}: COMPILE REFUSED rc={rc} stderr={stderr[:200]!r}")
                continue
            stats["compiled"] += 1
            in_path = os.path.join(progdir, f"{tag}.in")
            out_path = os.path.join(progdir, f"{tag}.out")
            for u in G.GRID:
                total_pairs += 1; stats["pairs"] += 1
                rc, status, out_bytes, stderr = run_one(nanorun, bin_path, u, in_path, out_path)
                want_big = expect_big_at(u)
                want_val = expect_val(u)
                if rc == 3:
                    findings.append({"tier": 2, "kind": "TRAP", "axis": axname, "name": name, "src_path": src_path,
                                      "u": u, "stderr": stderr})
                    P(f"[{axname}.{i}] u={u}: TRAP! {stderr[:200]!r}")
                    continue
                if status == -75:
                    got_big = True; got_val = None
                elif status == 0:
                    got_big = False
                    got_val = int.from_bytes(out_bytes, "little") if out_bytes else None
                else:
                    # other status (-12 OOM, -105 cap, -34, or unknown) with a generous default work budget:
                    # should never happen for these small programs -- flag as an oddity/possible tier-3 confusion
                    findings.append({"tier": 3, "kind": "UNEXPECTED_STATUS", "axis": axname, "name": name,
                                      "src_path": src_path, "u": u, "status": status, "want_big": want_big,
                                      "want_val": want_val, "stderr": stderr})
                    P(f"[{axname}.{i}] u={u}: UNEXPECTED STATUS {status} stderr={stderr[:200]!r}")
                    continue
                if got_big != want_big:
                    sev = "SPURIOUS_STOP" if got_big else "MISSED_STOP"
                    findings.append({"tier": 2, "kind": sev, "axis": axname, "name": name, "src_path": src_path,
                                      "u": u, "status": status, "want_big": want_big, "want_val": want_val,
                                      "stderr": stderr})
                    stats["bad"] += 1
                    P(f"[{axname}.{i}] u={u}: {sev} (got_big={got_big} want_big={want_big}) src={src_path}")
                    continue
                if want_big:
                    continue
                if got_val != want_val:
                    findings.append({"tier": 1, "kind": "WRONG_VALUE", "axis": axname, "name": name,
                                      "src_path": src_path, "u": u, "got_val": got_val, "want_val": want_val})
                    stats["bad"] += 1
                    P(f"[{axname}.{i}] u={u}: WRONG VALUE got={got_val} want={want_val} src={src_path}")
        axis_stats[axname] = stats
        P(f"=== axis {axname}: {stats}")

    elapsed = time.time() - t0
    summary = {"total_progs": total_progs, "total_pairs": total_pairs, "axis_stats": axis_stats,
               "n_findings_tier123": len(findings), "n_oddities": len(oddities), "elapsed_s": elapsed}
    P("=== SUMMARY ===", json.dumps(summary, indent=1))
    json.dump({"summary": summary, "findings": findings, "oddities": oddities},
               open(os.path.join(outdir, "axes_summary.json"), "w"), indent=1)
    P("findings:", len(findings), "oddities:", len(oddities))
    for f in findings[:20]:
        P("FINDING:", json.dumps(f)[:400])

if __name__ == "__main__":
    main()
