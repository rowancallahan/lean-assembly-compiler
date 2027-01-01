#!/usr/bin/env python3
"""run_fuzz.py CHECK NANORUN B2BIN OUTDIR [N_PER_AXIS] [SEED]: WEIRD round five random fuzz of nano's
Option/fields feature area (Testing/notes/NEW_FOR_PROGRAMS.md).  For each randomly generated program
(gen.py, axes a/b/bs/c/d/do): does real Lean 4.35.0-rc3 elaborate it and what does #eval give on a batch
of representative inputs (harness.py, via `lean`); does nano's own front-end rule (`check`, numrule) accept
or refuse it; if nano accepts, compile it for real with B2BIN and run the result with NANORUN on the same
inputs, and compare byte-for-byte against real Lean's answer.  STOPS IMMEDIATELY and prints a CRITICAL
banner the instant nano's compiled binary wrongly accepts (Lean refuses) or computes a different value than
real Lean on some input.  UNPROVEN test glue, WEIRD round5."""
import collections, json, os, random, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen, harness

CH, RUNNER, B2, OUT = sys.argv[1:5]
CH, RUNNER, B2, OUT = map(os.path.abspath, (CH, RUNNER, B2, OUT))
N = int(sys.argv[5]) if len(sys.argv) > 5 else 500
SEED = int(sys.argv[6]) if len(sys.argv) > 6 else 20270101
os.makedirs(OUT, exist_ok=True)

# axis groups: which test inputs each axis gets.  LOOP inputs are longer and deliberately include a lone
# \r (13 not followed by 10) beside a CRLF pair, since the loop/Option axis is nano's closest thing to
# line-oriented byte-stream scanning.
INPUTS_SHORT = [(0, 0), (1, 200), (3, 1), (8, 5), (255, 255), (0, 1)]
INPUTS_LOOP = [
    (0, 0), (1, 200), (3, 1), (8, 5),
    (5, 5, 13, 10, 7, 9),      # CRLF inside the stream
    (5, 5, 13, 7, 9, 11),      # LONE \r (13 not followed by 10) inside the stream
    (13,),                      # a single lone \r, the whole input
    (13, 10),                   # a single CRLF pair, the whole input
    (255, 255, 255, 255, 255, 255, 255, 255),
    (0,),
]
AXIS_INPUTS = {"a": INPUTS_SHORT, "c": INPUTS_SHORT, "d": INPUTS_SHORT, "do": INPUTS_SHORT, "b": INPUTS_LOOP, "bs": INPUTS_LOOP}

rng = random.Random(SEED)
all_progs = []  # (axis, idx, text)
for axis, f in gen.AXES.items():
    for j in range(N):
        all_progs.append((axis, j, f(rng, j)))
print(f"generated {len(all_progs)} programs across axes {sorted(gen.AXES)}", flush=True)


def write_input(path, tup):
    open(path, "wb").write(bytes(tup))


def lean_vals(l):
    """L[i] is ';'.join(per-input ' '.join(byte)) or None"""
    if l is None:
        return None
    return [tuple(int(b) for b in part.split()) for part in l.split(";")]


crit = []  # critical findings
totals = collections.Counter()
per_axis = collections.Counter()
mismatch_examples = []
oddities = []

by_axis = collections.defaultdict(list)
for axis, j, t in all_progs:
    by_axis[axis].append((j, t))

compiled_ok = 0
compared = 0
compared_match = 0
refused_by_check = 0
accepted_by_check = 0
lean_accepts_total = 0

for axis, items in by_axis.items():
    INPUTS = AXIS_INPUTS[axis]
    texts = [t for _, t in items]
    idxs = [j for j, _ in items]
    t0 = time.time()
    R = harness.run(CH, f"{OUT}/h_{axis}", texts, INPUTS)
    print(f"axis {axis}: {len(texts)} programs, harness {time.time()-t0:.1f}s", flush=True)
    for (j, t), (l, v) in zip(items, R):
        totals["total"] += 1
        per_axis[axis] += 1
        ok_nano = v.startswith("ok")
        lean_ok = l is not None
        lean_accepts_total += lean_ok
        if ok_nano:
            accepted_by_check += 1
        else:
            refused_by_check += 1
        if ok_nano and not lean_ok:
            crit.append(("FRONTEND wrong accept (check, not yet the compiled binary)", axis, j, t, None, v))
            continue
        if ok_nano and lean_ok:
            nv = v[5:]
            lv = l
            if nv != lv:
                crit.append(("FRONTEND wrong value (check's own sem, not yet the compiled binary)", axis, j, t, lv, nv))
                continue
        if not ok_nano:
            continue
        # nano's front end accepts: compile for real with B2.bin and run on the same inputs.
        base = f"{OUT}/prog_{axis}_{j}"
        open(base + ".lean", "w").write(t)
        cp = subprocess.run([RUNNER, B2, base + ".lean", base + ".bin", "896"], capture_output=True, text=True)
        if cp.returncode == 4:
            oddities.append(("check accepts but B2.bin's real compiler refuses (front-end variance, not yet a Lean mismatch)", axis, j, t, cp.stderr.strip()))
            continue
        if cp.returncode == 3:
            crit.append(("COMPILER TRAP while compiling a program check accepted", axis, j, t, None, cp.stderr.strip()))
            continue
        if cp.returncode != 0:
            oddities.append(("B2.bin compile returned unusual exit code", axis, j, t, cp.returncode, cp.stderr.strip()))
            continue
        compiled_ok += 1
        lvals = lean_vals(l)
        ok_all = True
        per_input_results = []
        for k, inp in enumerate(INPUTS):
            inf = base + f".in{k}"
            outf = base + f".out{k}"
            write_input(inf, inp)
            rp = subprocess.run([RUNNER, base + ".bin", inf, outf], capture_output=True, text=True)
            per_input_results.append((inp, rp.returncode, rp.stderr.strip()))
            if rp.returncode == 3:
                crit.append(("RUNTIME TRAP executing a program both Lean and nano accepted", axis, j, t, lvals, ("TRAP", rp.stderr.strip(), inp)))
                ok_all = False
                break
            if rp.returncode == 0:
                got = tuple(open(outf, "rb").read())
                want = lvals[k] if lvals else None
                compared += 1
                if want is not None and got != want:
                    crit.append(("MISMATCH: compiled binary's real output differs from real Lean's", axis, j, t, want, (got, inp, rp.stderr.strip())))
                    ok_all = False
                    break
                elif want is not None:
                    compared_match += 1
            # returncode 1 (status -12/-105/-34): a legitimate non-zero status; nothing to compare (no output),
            # just record it as an oddity if it is surprising for such a tiny program.
            elif rp.returncode == 1:
                oddities.append(("nonzero status on a small generated program", axis, j, t, rp.stderr.strip(), inp))
        if crit:
            break
    if crit:
        break

if crit:
    print("\n" + "=" * 70)
    print("CRITICAL FINDING(S) -- STOPPING THE RUN IMMEDIATELY")
    print("=" * 70)
    for kind, axis, j, t, want, got in crit:
        print(f"\n--- {kind} (axis {axis}, #{j}) ---")
        print("PROGRAM TEXT:\n" + t)
        print("real Lean's answer:", want)
        print("nano's answer/info:", got)
    open(f"{OUT}/CRITICAL.json", "w").write(json.dumps(
        [{"kind": k, "axis": a, "idx": j, "text": t, "want": repr(w), "got": repr(g)} for k, a, j, t, w, g in crit],
        indent=1))
    sys.exit(1)

summary = {
    "total_generated": totals["total"],
    "per_axis": dict(per_axis),
    "lean_accepts": lean_accepts_total,
    "nano_check_accepts": accepted_by_check,
    "nano_check_refuses": refused_by_check,
    "compiled_ok_with_B2": compiled_ok,
    "compared_against_real_lean": compared,
    "compared_match": compared_match,
    "compared_mismatch": compared - compared_match,
    "oddities_count": len(oddities),
}
print("\n" + json.dumps(summary, indent=1))
open(f"{OUT}/summary.json", "w").write(json.dumps(summary, indent=1))
with open(f"{OUT}/oddities.log", "w") as f:
    for o in oddities:
        f.write(repr(o) + "\n")
print(f"\nwrote {OUT}/summary.json and {OUT}/oddities.log ({len(oddities)} oddities)")
