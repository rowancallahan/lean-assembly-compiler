#!/usr/bin/env python3
"""both.py: run a batch of nano programs (each must define `def m (x : List UInt8) : List UInt8`)
through both nanorun (B2.bin) and real Lean 4.35.0-rc3, and compare.
Usage: python3 both.py cases.json outdir
cases.json: list of {"name": str, "src": str}
Writes outdir/results.json: list of {"name", "nano": "refuse"|bytes-hex|"trap", "lean": "refuse"|bytes-hex, "lean_err": str}
"""
import sys, os, json, subprocess, re

HERE = os.path.dirname(os.path.abspath(__file__))
NANORUN = os.path.join(HERE, "nanorun")
B2 = os.path.join(HERE, "B2.bin")
LEAN = "/root/.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean"
PRELUDE = open(os.path.join(HERE, "Prelude.lean")).read()
PRELUDE = "set_option linter.all false\n" + PRELUDE[PRELUDE.index("def rd"):]

INP = [b"", bytes([7]), bytes([200, 100, 1]), bytes([0, 255, 10, 10, 65, 3, 128])]

def run_nano(src, workdir, tag):
    srcf = os.path.join(workdir, f"{tag}.lean")
    binf = os.path.join(workdir, f"{tag}.bin")
    with open(srcf, "w") as f:
        f.write(src)
    r = subprocess.run([NANORUN, B2, srcf, binf], capture_output=True, text=True)
    if r.returncode != 0 or not os.path.exists(binf):
        return {"status": "refuse", "detail": (r.stdout + r.stderr).strip()[:200]}
    outs = []
    for i, inp in enumerate(INP):
        inf = os.path.join(workdir, f"{tag}.in{i}")
        outf = os.path.join(workdir, f"{tag}.out{i}")
        with open(inf, "wb") as f:
            f.write(inp)
        r2 = subprocess.run([NANORUN, binf, inf, outf], capture_output=True, text=True)
        if r2.returncode == 0 and os.path.exists(outf):
            with open(outf, "rb") as f:
                outs.append(f.read().hex())
        else:
            outs.append(f"RUNFAIL:{r2.returncode}:{(r2.stdout+r2.stderr).strip()[:100]}")
    return {"status": "ok", "outs": outs}

def run_lean_one(tag, src, workdir):
    """Run ONE case in its own file/process, to avoid cross-case resource-exhaustion
    artifacts (e.g. maxHeartbeats/well-founded recursion falling back to `sorry`) that
    batching many defs into a single file can spuriously cause."""
    inplit = "[" + ", ".join("[" + ", ".join(str(x) for x in inp) + "]" for inp in INP) + "]"
    s = PRELUDE + "set_option maxHeartbeats 4000000\n"
    s += f"namespace T_{tag}\n{src}\nend T_{tag}\n"
    s += f'#eval ("V{tag}=" ++ ";".intercalate (({inplit} : List (List UInt8)).map fun a => " ".intercalate ((T_{tag}.m a).map fun bv => toString bv.toNat)))\n'
    f = os.path.join(workdir, f"one_{tag}.lean")
    with open(f, "w") as fh:
        fh.write(s)
    r = subprocess.run([LEAN, "-DmaxErrors=1000000", f], capture_output=True, text=True)
    o = r.stdout + r.stderr
    m = re.search(r'"V' + re.escape(tag) + r'=([^"]*)"', o)
    if m:
        return {"status": "ok", "outs": m.group(1).split(";")}
    return {"status": "refuse", "detail": o.strip()[:400]}

def run_lean_batch(cases, workdir):
    """cases: list of (tag, src). Returns dict tag -> {"status":"ok","outs":[...]} or {"status":"refuse","detail":...}
    Runs each case in its own lean process (in parallel) rather than batched in one file."""
    import concurrent.futures
    results = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(run_lean_one, tag, src, workdir): tag for tag, src in cases}
        for fut in concurrent.futures.as_completed(futs):
            tag = futs[fut]
            results[tag] = fut.result()
    return results

def main():
    casesf, outdir = sys.argv[1], sys.argv[2]
    os.makedirs(outdir, exist_ok=True)
    cases = json.load(open(casesf))
    results = []
    lean_batch = [(c["name"], c["src"]) for c in cases]
    lean_results = run_lean_batch(lean_batch, outdir)
    for c in cases:
        tag = c["name"]
        nano_res = run_nano(c["src"], outdir, tag)
        results.append({"name": tag, "nano": nano_res, "lean": lean_results.get(tag)})
    with open(os.path.join(outdir, "results.json"), "w") as f:
        json.dump(results, f, indent=1)
    print(f"done: {len(results)} cases -> {outdir}/results.json")

if __name__ == "__main__":
    main()
