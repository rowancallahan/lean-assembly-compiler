#!/usr/bin/env python3
"""run_axes_arm.py: STEP 3 (ARM) of WEIRD round six (binary layer).  Smaller version of run_axes.py: generates
programs from gens_full.py's AXES, compiles each to RISC-V machine code with the real B2.bin via nanorun,
translates that RISC-V code to ARM64 with the real rv2arm translator (rv2arm.sh / rv2arm_arm.bin), and runs the
translated ARM64 code on qemu-aarch64 via the (locally patched, variable-work-size) shim_arm_fine, comparing
against the same Python ground truth run_axes.py uses.

usage: run_axes_arm.py B2.bin NANORUN RV2ARM_DIR SHIM_ARM_STOCK SHIM_ARM_FINE QEMU_AARCH64 OUTDIR SEED N_PER_AXIS
"""
import os, sys, subprocess, random, json, time

H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, H)
import gens_full as G

def compile_rv(nanorun, b2, src_path, bin_path):
    r = subprocess.run([nanorun, b2, src_path, bin_path], capture_output=True, text=True)
    ok = os.path.exists(bin_path) and os.path.getsize(bin_path) > 0
    return ok, r.returncode, r.stderr

def translate(rv2arm_dir, qemu, shim_arm_stock, rv_bin_path, arm_bin_path):
    run_cmd = f"{qemu} {shim_arm_stock} {os.path.join(rv2arm_dir, 'rv2arm_arm.bin')}"
    env = dict(os.environ, RUN=run_cmd)
    with open(arm_bin_path, "wb") as outf:
        r = subprocess.run([os.path.join(rv2arm_dir, "rv2arm.sh"), rv_bin_path], stdout=outf, stderr=subprocess.PIPE,
                            text=False, env=env)
    ok = r.returncode == 0 and os.path.exists(arm_bin_path) and os.path.getsize(arm_bin_path) > 0
    return ok, r.stderr.decode(errors="replace") if r.stderr else ""

def run_arm(qemu, shim_arm_fine, arm_bin_path, u, in_path, out_path, work_bytes=None):
    open(in_path, "wb").write(bytes([u]))
    args = [qemu, shim_arm_fine, arm_bin_path] + ([str(work_bytes)] if work_bytes is not None else [])
    with open(in_path, "rb") as inf, open(out_path, "wb") as outf:
        r = subprocess.run(args, stdin=inf, stdout=outf, stderr=subprocess.PIPE, text=False, timeout=30)
    stderr = r.stderr.decode(errors="replace") if r.stderr else ""
    status = None
    if "status " in stderr:
        try:
            status = int(stderr.split("status ", 1)[1].split(",", 1)[0].strip())
        except ValueError:
            status = None
    out_bytes = open(out_path, "rb").read() if os.path.exists(out_path) else b""
    return r.returncode, status, out_bytes, stderr

def main():
    b2, nanorun, rv2arm_dir, shim_arm_stock, shim_arm_fine, qemu, outdir, seed, n_per_axis = sys.argv[1:10]
    n_per_axis = int(n_per_axis)
    os.makedirs(outdir, exist_ok=True)
    progdir = os.path.join(outdir, "progs"); os.makedirs(progdir, exist_ok=True)
    log = open(os.path.join(outdir, "arm_axes_run.log"), "w")
    def P(*a):
        s = " ".join(str(x) for x in a); print(s); log.write(s + "\n"); log.flush()

    findings = []; oddities = []
    total_progs = 0; total_pairs = 0; axis_stats = {}
    t0 = time.time()
    for axname, genf in G.AXES.items():
        r = random.Random(f"{seed}/arm/{axname}")
        stats = {"progs": 0, "compiled": 0, "translated": 0, "pairs": 0, "bad": 0}
        for i in range(n_per_axis):
            name, src, expect_big_at, expect_val = genf(r)
            total_progs += 1; stats["progs"] += 1
            tag = f"{axname}.{i}"
            src_path = os.path.join(progdir, f"{tag}.src"); open(src_path, "w").write(src)
            rv_bin = os.path.join(progdir, f"{tag}.rv.bin")
            ok, rc, stderr = compile_rv(nanorun, b2, src_path, rv_bin)
            if not ok:
                oddities.append({"axis": axname, "name": name, "event": "compile_refused", "stderr": stderr[:300]})
                P(f"[{axname}.{i}] {name}: COMPILE REFUSED")
                continue
            stats["compiled"] += 1
            arm_bin = os.path.join(progdir, f"{tag}.arm.bin")
            ok2, tstderr = translate(rv2arm_dir, qemu, shim_arm_stock, rv_bin, arm_bin)
            if not ok2:
                findings.append({"tier": 2, "kind": "TRANSLATE_FAIL", "axis": axname, "name": name, "stderr": tstderr[:300]})
                P(f"[{axname}.{i}] {name}: TRANSLATE FAIL {tstderr[:200]!r}")
                continue
            stats["translated"] += 1
            in_path = os.path.join(progdir, f"{tag}.in"); out_path = os.path.join(progdir, f"{tag}.out")
            for u in G.GRID:
                total_pairs += 1; stats["pairs"] += 1
                rc, status, out_bytes, stderr = run_arm(qemu, shim_arm_fine, arm_bin, u, in_path, out_path)
                want_big = expect_big_at(u); want_val = expect_val(u)
                if status == -75:
                    got_big = True
                elif status == 0:
                    got_big = False
                    got_val = int.from_bytes(out_bytes, "little") if out_bytes else None
                else:
                    findings.append({"tier": 3, "kind": "UNEXPECTED_STATUS", "axis": axname, "name": name, "u": u,
                                      "status": status, "want_big": want_big, "stderr": stderr})
                    P(f"[{axname}.{i}] u={u}: UNEXPECTED STATUS {status}")
                    continue
                if got_big != want_big:
                    sev = "SPURIOUS_STOP" if got_big else "MISSED_STOP"
                    findings.append({"tier": 2, "kind": sev, "axis": axname, "name": name, "u": u, "status": status,
                                      "want_big": want_big})
                    stats["bad"] += 1
                    P(f"[{axname}.{i}] u={u}: {sev}")
                    continue
                if want_big:
                    continue
                if got_val != want_val:
                    findings.append({"tier": 1, "kind": "WRONG_VALUE", "axis": axname, "name": name, "u": u,
                                      "got_val": got_val, "want_val": want_val})
                    stats["bad"] += 1
                    P(f"[{axname}.{i}] u={u}: WRONG VALUE got={got_val} want={want_val}")
        axis_stats[axname] = stats
        P(f"=== axis {axname}: {stats}")

    elapsed = time.time() - t0
    summary = {"total_progs": total_progs, "total_pairs": total_pairs, "axis_stats": axis_stats,
               "n_findings": len(findings), "n_oddities": len(oddities), "elapsed_s": elapsed}
    P("=== ARM SUMMARY ===", json.dumps(summary, indent=1))
    json.dump({"summary": summary, "findings": findings, "oddities": oddities},
               open(os.path.join(outdir, "arm_axes_summary.json"), "w"), indent=1)

if __name__ == "__main__":
    main()
