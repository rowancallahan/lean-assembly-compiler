#!/usr/bin/env python3
"""arm_verify.py: STEP 3 (ARM) of WEIRD round six, binary layer -- persistent version.  Translates the key
step2 RISC-V test binaries (shapeB, shapeC, interA9, interB9) to ARM64 with the real translator (rv2arm.sh /
rv2arm_arm.bin) and re-runs the same fine-grained OOM-vs-overflow boundary sweeps on qemu-aarch64 (via
shim_arm_fine, a locally patched copy of shim_arm.c taking a literal work-byte-count 2nd arg), writing results
to arm_verify.log / arm_verify_summary.json so they survive even if the interactive session is interrupted.
"""
import os, subprocess, sys, json

H = os.path.dirname(os.path.abspath(__file__))
os.chdir(H)
RV2ARM_DIR = os.path.abspath("../../../v2self/arm")
QEMU = subprocess.run(["which", "qemu-aarch64"], capture_output=True, text=True).stdout.strip()
SHIM_ARM_STOCK = os.path.abspath("shim_arm_stock")
SHIM_ARM_FINE = os.path.abspath("shim_arm_fine")

def translate(rv_bin, arm_bin):
    run_cmd = f"{QEMU} {SHIM_ARM_STOCK} {os.path.join(RV2ARM_DIR, 'rv2arm_arm.bin')}"
    env = dict(os.environ, RUN=run_cmd)
    with open(arm_bin, "wb") as outf:
        r = subprocess.run([os.path.join(RV2ARM_DIR, "rv2arm.sh"), os.path.abspath(rv_bin)], stdout=outf,
                            stderr=subprocess.PIPE, env=env)
    ok = r.returncode == 0 and os.path.exists(arm_bin) and os.path.getsize(arm_bin) > 0
    return ok, r.stderr.decode(errors="replace")

def run_arm(arm_bin, in_path, work_bytes=None):
    out = "/tmp/_armverify_out.bin"
    args = [QEMU, SHIM_ARM_FINE, arm_bin] + ([str(work_bytes)] if work_bytes is not None else [])
    with open(in_path, "rb") as inf, open(out, "wb") as outf:
        r = subprocess.run(args, stdin=inf, stdout=outf, stderr=subprocess.PIPE, timeout=30)
    stderr = r.stderr.decode(errors="replace")
    status = None
    if "status " in stderr:
        try: status = int(stderr.split("status ", 1)[1].split(",", 1)[0].strip())
        except ValueError: pass
    data = open(out, "rb").read() if os.path.exists(out) else b""
    return r.returncode, status, data

def sweep(arm_bin, in_path, lo, hi, step=8):
    out = []
    v = lo
    while v <= hi:
        rc, st, data = run_arm(arm_bin, in_path, v)
        out.append((v, st))
        v += step
    return out

def main():
    log = open("arm_verify.log", "w")
    def P(*a):
        s = " ".join(str(x) for x in a); print(s); log.write(s + "\n"); log.flush()

    if not QEMU:
        P("qemu-aarch64 NOT FOUND -- ARM not reachable in this container.")
        json.dump({"arm_reachable": False}, open("arm_verify_summary.json", "w"), indent=1)
        return

    P(f"qemu-aarch64 found at {QEMU}. Translator dir: {RV2ARM_DIR}")
    results = {"arm_reachable": True}

    names = ["shapeB", "shapeC", "interA9", "interB9"]
    arm_bins = {}
    for n in names:
        rv_bin = f"step2/{n}.bin"
        arm_bin = f"step2/{n}.arm.bin"
        ok, err = translate(rv_bin, arm_bin)
        P(f"translate {n}: ok={ok} size={os.path.getsize(arm_bin) if ok else 0} err={err[:200] if not ok else ''}")
        if not ok:
            results[f"{n}_translate_failed"] = err[:500]
            continue
        arm_bins[n] = arm_bin

    # sanity: stock shim_arm (fixed 1GiB work) should give the same status as RISC-V at generous budget
    P("\n=== sanity: ARM (stock shim, 1GiB work) vs RISC-V (nanorun, default 512MiB) on u=0 / u=1 ===")
    import subprocess as sp
    for n in names:
        if n not in arm_bins: continue
        for inb in ("in0", "in1"):
            inp = f"step2/{inb}.bin"
            rc, st_arm, data_arm = run_arm(arm_bins[n], inp)  # default = stock 1<<30 via shim_arm_fine w/ no 2nd arg
            r = sp.run(["./nanorun", f"step2/{n}.bin", inp, "/tmp/_rvverify_out.bin"], capture_output=True, text=True)
            st_rv = None
            if "status " in r.stderr:
                try: st_rv = int(r.stderr.split("status ", 1)[1].split(" ", 1)[0])
                except ValueError: pass
            data_rv = open("/tmp/_rvverify_out.bin", "rb").read() if os.path.exists("/tmp/_rvverify_out.bin") else b""
            match = "n/a" if st_arm != 0 or st_rv != 0 else ("MATCH" if data_arm == data_rv else "DIFFER")
            P(f"{n} {inb}: ARM status={st_arm} RV status={st_rv} output_match={match}")
            results.setdefault("sanity", {})[f"{n}_{inb}"] = {"arm_status": st_arm, "rv_status": st_rv, "output_match": match}

    # fine boundary sweeps, mirroring step2_sweep.py's RISC-V results
    sweep_ranges = {
        "shapeC": (3048, 3848),      # expect flip at 3440/3448 on RISC-V
        "interA9": (2176, 2776),    # expect flip ~2476/2484 on RISC-V
        "interB9": (2320, 2920),    # expect flip ~2620/2628 on RISC-V
    }
    inb = "step2/in1.bin"
    for n, (lo, hi) in sweep_ranges.items():
        if n not in arm_bins: continue
        P(f"\n=== ARM fine sweep: {n} u=1, range [{lo},{hi}] ===")
        sw = sweep(arm_bins[n], inb, lo, hi, step=8)
        flips = [(sw[i][0], sw[i][1], sw[i + 1][0], sw[i + 1][1]) for i in range(len(sw) - 1) if sw[i][1] != sw[i + 1][1]]
        unexpected = [(v, s) for v, s in sw if s not in (-12, -75)]
        P(f"{n}: {len(sw)} points, transitions={flips}, unexpected={unexpected[:10]}")
        results[f"{n}_arm_sweep"] = {"n_points": len(sw), "transitions": flips, "unexpected": unexpected[:10]}

    json.dump(results, open("arm_verify_summary.json", "w"), indent=1, default=str)
    P("\nWrote arm_verify_summary.json")

if __name__ == "__main__":
    main()
