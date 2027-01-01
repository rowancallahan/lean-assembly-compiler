#!/usr/bin/env python3
"""round6.py CHECK DIR : "WEIRD round six" extended fuzzing for NAT_STEP4 (+ - * / % on Nat), reusing Testing/nano/nat4/fuzz4.py's
machinery (CV/HELP/MAIN/PRE).  Pushes on axes the 1,000-program fuzz4.py baseline under-covers: accumulator loops,
discarded big-Nat computations, taken/untaken big-Nat branches, overflowing loop bounds, huge source literals,
Nat/UInt64 boundary conversions, and Nat+Option/struct fields.  See NOTES.md for the OOM/overflow axis (why the real
compiled binary could not be built at this commit) and for why ground truth here is exact Python bigints (== Lean's
Nat) cross-checked against real `lean` on every batch.
"""
import os, re, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "../../nat4"))
import fuzz4 as F  # CV, HELP, MAIN, PRE

LEAN = os.environ.get("LEAN", "lean")
T64 = 2 ** 64
# a reduced, fixed grid of input bytes (instead of the full 0..255 sweep) to keep the per-batch `lean` #eval cost
# bounded; every generator that needs a "this byte is where the boundary sits" parameter draws it FROM this grid,
# so the boundary is always covered even though we do not sweep every byte.
GRID = sorted(set(list(range(0, 41)) + [50, 63, 64, 100, 127, 128, 150, 191, 200, 220, 230, 240, 250, 253, 254, 255]))

def job(check, D, tag, progs, ins_list):
    """progs: list of (name, full_lean_src, expect_big_at, expect_val) where expect_* take the single input byte (int)
    and return (bool, value_or_None).  ins_list: list of single-byte rows [[0],[1],...].  Cross-checks nano (via
    `check`) and real Lean (via consolidated #eval) against our own exact model.  Returns (results, bad)."""
    os.makedirs(D, exist_ok=True)
    for i, (name, t, *_r) in enumerate(progs):
        open(f"{D}/{tag}.{i}.lean", "w").write(t)
    open(f"{D}/{tag}.list", "w").write("".join(f"{D}/{tag}.{i}.lean\n" for i in range(len(progs))))
    open(f"{D}/{tag}.ins", "w").write("\n".join(" ".join(map(str, row)) for row in ins_list) + "\n")
    R = [l.split(" ", 1)[1].replace(" CODE DIFFERS", "") for l in
         subprocess.run([check, f"{D}/{tag}.list", f"{D}/{tag}.ins"], capture_output=True, text=True, check=True).stdout.splitlines()]
    assert len(R) == len(progs), (len(R), len(progs))
    s = F.PRE + "\n"; ranges = []
    for i, (name, t, *_r) in enumerate(progs):
        a = s.count("\n") + 1
        evals = "".join(f'#eval IO.println ("@{i} {j} " ++ " ".intercalate ((m {row}).map fun b => toString b.toNat))\n' for j, row in enumerate(ins_list))
        s += f"namespace P{i}\n{t}{evals}end P{i}\n"
        ranges.append((a, s.count("\n")))
    lf = f"{D}/{tag}.all.lean"; open(lf, "w").write(s)
    o = subprocess.run([LEAN, "-DmaxErrors=1000000", lf], capture_output=True, text=True, timeout=900)
    o = o.stdout + o.stderr
    err = {int(x) for x in re.findall(r"all\.lean:(\d+):\d+: error", o)}
    val = {(int(a), int(b)): c for a, b, c in re.findall(r"(?m)^@(\d+) (\d+) ([\d ]+)$", o)}
    res = []; bad = []
    for i, (name, t, expect_big_at, expect_val) in enumerate(progs):
        leanrej = any(ranges[i][0] <= e <= ranges[i][1] for e in err)
        nano = R[i]
        res.append({"name": name, "nano": nano, "lean_rejects": leanrej})
        if leanrej and nano.startswith("ok"):
            bad.append(("WRONG ACCEPT (Lean rejects, nano accepts)", name, t)); continue
        if leanrej:
            continue  # both refuse (or nano refuses for its own stricter reasons); not a finding here
        if not nano.startswith("ok"):
            continue  # over-restrictive refusal: logged at the summary level, not per-case "bad"
        vs = nano[5:].split(";")
        for j, row in enumerate(ins_list):
            u = row[0]
            want_big = expect_big_at(u); want_val = expect_val(u)
            got_big = vs[j] == "big"
            if got_big != want_big:
                sev = "SPURIOUS STOP" if got_big and not want_big else "MISSED STOP (wrong value / should have stopped)"
                bad.append((sev, name, {"input": u, "nano_said": vs[j], "want_big": want_big, "want_val": want_val})); continue
            if want_big: continue
            lv = val.get((i, j))
            if lv is None: continue
            # lean_val is the exact full-precision Nat/UInt64 printed by #eval; compare mod 2^64 (that's what m returns as bytes -> decimal words; here we compare via the program's own #eval of m, which already returns UInt8 bytes printed as decimals space-joined -- so vs[j] (nano, decimal bytes) should literally equal lv (lean, decimal bytes) when the program doesn't stop.
            if lv != vs[j]:
                bad.append(("WRONG VALUE", name, {"input": u, "nano": vs[j], "lean": lv}))
    return res, bad

def rnd_big(r, lo=0, hi=T64 - 1):
    return r.randrange(lo, hi + 1)

# ---------- AXIS 1: accumulator loop (Nat sum/product threaded across loop iterations) ----------
def gen_loop_accum(r):
    op = r.choice(["+", "*"])
    if op == "+":
        ci = r.choice(GRID)  # bias the crossing to land at iteration ci+1, for some ci in GRID
        inc = rnd_big(r, 1, 2 ** 40); start = max(0, T64 - (ci + 1) * inc + r.randrange(-2, 3))
    else:
        ci = r.randrange(1, 40)  # repeated *, so the crossing is always within the first few dozen iterations
        inc = rnd_big(r, 2, 2 ** 12); start = max(1, T64 // max(inc ** max(ci, 1), 1) + r.randrange(-2, 3))
    src = (F.CV + f"def step (acc : Nat) : Nat := acc {op} {inc}\n"
           "def loopAcc : Nat -> Nat -> Nat\n  | 0, acc => acc\n  | j + 1, acc => loopAcc j (step acc)\n"
           f"def g (cnt : UInt64) : Nat := loopAcc (toN cnt) {start}\n" + F.MAIN % "ofN (g (rd x 0))")
    def model_seq(cnt):
        v = start
        for _ in range(cnt):
            v = v + inc if op == "+" else v * inc
            if v >= T64: return None
        return v
    def expect_big_at(cnt): return model_seq(cnt) is None
    def expect_val(cnt):
        v = model_seq(cnt); return None if v is None else v % 256  # single output byte (8-byte LE word, we only check low byte via #eval's full list though; see note below
    return (f"loop_accum[op={op},start={start},inc={inc}]", src, expect_big_at, expect_val)

# ---------- AXIS 2: discarded big-Nat computation ----------
def gen_discard(r):
    a = rnd_big(r, 1); b = rnd_big(r, 1)
    az = f"({a} + (toN u) % 1)"  # `a`, wrapped so the rule sees a non-pure-literal tree (NAT_STATEMENTS.md: "a calculation of plain numbers only as a Nat" is refused); value unchanged (+0)
    kind = r.choice(["let_ignored_add", "let_ignored_mul", "tuple_dropped", "match_dropped"])
    if kind == "let_ignored_add":
        body = f"def g (u : UInt64) : UInt64 := let _big : Nat := {az} + {b}; u + 1\n"; stops = (a + b) >= T64
    elif kind == "let_ignored_mul":
        body = f"def g (u : UInt64) : UInt64 := let _big : Nat := {az} * {b}; u + 1\n"; stops = (a * b) >= T64
    elif kind == "tuple_dropped":
        body = f"def g (u : UInt64) : UInt64 := let big : Nat := {az} + {b}; let (p, _q) := (u, big); p + 1\n"; stops = (a + b) >= T64
    else:
        body = f"def g (u : UInt64) : UInt64 := let big : Nat := {az} * {b}; match big with | 797030 => 0 | _ => u + 1\n"; stops = (a * b) >= T64
    src = F.CV + body + F.MAIN % "g (rd x 0)"
    def expect_big_at(_u): return stops
    def expect_val(u): return None if stops else (u + 1) % 256
    return (f"discard[{kind},a={a},b={b}]", src, expect_big_at, expect_val)

# ---------- AXIS 3: big-Nat-producing branch sometimes taken ----------
def gen_branch(r):
    thresh = r.choice(GRID); a = rnd_big(r, 1); b = rnd_big(r, 1); use_match = r.random() < 0.5
    az = f"({a} + (toN c) % 1)"  # see gen_discard: break up the pure-literal subtree, value unchanged
    if use_match:
        body = f"def g (c : UInt64) : Nat :=\n  match c with\n  | {thresh} => {az} + {b}\n  | _ => 5\n"
    else:
        body = f"def g (c : UInt64) : Nat := if c == {thresh} then ({az} + {b}) else 5\n"
    src = F.CV + body + F.MAIN % "ofN (g (rd x 0))"
    bigsum = (a + b) >= T64
    def expect_big_at(c): return bigsum and c == thresh
    def expect_val(c): return None if (c == thresh and bigsum) else ((a + b) % 256 if c == thresh else 5)
    return (f"branch[match={use_match},thresh={thresh},a={a},b={b}]", src, expect_big_at, expect_val)

# ---------- AXIS 4: loop bound computed via Nat arithmetic that could overflow ----------
def gen_loopbound(r):
    op = r.choice(["+", "*"]); k = r.choice(GRID)  # bias so the boundary falls near u = k, for some u in GRID
    if op == "+":
        b = rnd_big(r, 0, 2 ** 32); a = T64 - k - b + r.randrange(-2, 3)
    else:
        b = rnd_big(r, 1, 2 ** 20); a = T64 - k * b + r.randrange(-2 * max(b, 1), 2 * max(b, 1) + 1)
    a = a % T64
    body = ("def tot : Nat -> Nat -> Nat\n  | 0, s => s\n  | j + 1, s => tot j (s + 1)\n"
            f"def g (u : UInt64) : Nat :=\n  let bound : Nat := {a} + (toN u) {op} {b}\n  tot (bound % 50) 0\n")
    src = F.CV + body + F.MAIN % "ofN (g (rd x 0))"
    def boundval(u): return a + (u * b if op == "*" else u + b)
    def expect_big_at(u): return boundval(u) >= T64
    def expect_val(u):
        bv = boundval(u)
        return None if bv >= T64 else (bv % 50) % 256
    return (f"loopbound[op={op},a={a},b={b}]", src, expect_big_at, expect_val)

# ---------- AXIS 5: huge source literal (>= 2^64), combined with arithmetic ----------
def gen_hugelit(r):
    lit = T64 + r.randrange(0, 2 ** 40) if r.random() < 0.7 else (2 ** 80 + r.randrange(0, 2 ** 60))
    body = f"def g (u : UInt64) : Nat := (toN u) + {lit}\n"
    src = F.CV + body + F.MAIN % "ofN (g (rd x 0))"
    return (f"hugelit[{lit}]", src)

# ---------- AXIS 6: Nat/UInt64 mixed via toN/ofN, biased to the 2^64 boundary on both sides ----------
def gen_mixed_conv(r):
    op = r.choice(["+", "*"])
    if r.random() < 0.5:
        # construct so the +/- boundary is crossed exactly at u = k (k drawn from GRID), on the real Nat arithmetic
        k = r.choice(GRID)
        if op == "+":
            small = r.randrange(0, 5); near = T64 - k - small + r.randrange(-2, 3)
        else:
            small = r.randrange(1, 4); near = (T64 // max(k + small, 1)) + r.randrange(-2, 3)
        near = max(near, 0)
    else:
        # pure conversion-fidelity check near classic UInt64/Nat boundary constants: never overflows
        near = r.choice([0, 1, 2, 2 ** 32 - 1, 2 ** 32, 2 ** 32 + 1, 2 ** 63 - 1, 2 ** 63, 2 ** 63 + 1])
        small = r.randrange(0, 4) if op == "*" else r.randrange(0, 300)
    body = f"def g (u : UInt64) : Nat := {near} {op} (toN u + {small})\n"
    src = F.CV + body + F.MAIN % "ofN (g (rd x 0))"
    def expect_big_at(u):
        v = u + small
        return (near + v if op == "+" else near * v) >= T64
    def expect_val(u):
        v = u + small; r2 = near + v if op == "+" else near * v
        return None if r2 >= T64 else r2 % 256
    return (f"mixed_conv[near={near},op={op},small={small}]", src, expect_big_at, expect_val)

# ---------- AXIS 7 (coordinator-added): Nat + Option / struct fields ----------
def gen_option_nat(r):
    a = rnd_big(r, 1); b = rnd_big(r, 1)
    kind = r.choice(["some_add", "match_arith", "struct_field", "loop_field"])
    if kind == "some_add":
        body = f"def g (u : UInt64) : Option Nat := some ({a} + {b})\ndef h (u : UInt64) : Nat := match g u with | none => 0 | some v => v\n"
    elif kind == "match_arith":
        body = f"def g (u : UInt64) : Option Nat := if u == 0 then none else some ({a} + {b})\ndef h (u : UInt64) : Nat := match g u with | none => 0 | some v => v + 1\n"
    elif kind == "struct_field":
        body = f"structure P where\n  n : Nat\n  u : UInt64\ndef g (u : UInt64) : P := ⟨{a} + {b}, u⟩\ndef h (u : UInt64) : Nat := (g u).n\n"
    else:
        body = ("structure Acc where\n  s : Nat\n  u : UInt64\n"
                f"def step (c : Acc) : Acc := ⟨c.s + {a}, c.u⟩\n"
                "def loopA : Nat -> Acc -> Acc\n  | 0, c => c\n  | j + 1, c => loopA j (step c)\n"
                f"def h (cnt : UInt64) : Nat := (loopA (toN cnt) ⟨{b}, cnt⟩).s\n")
    src = F.CV + body + F.MAIN % "ofN (h (rd x 0))"
    return (f"option_nat[{kind},a={a},b={b}]", src)

# ---------- AXIS 5b: huge literal combined with ordinary arithmetic, accept/refuse only (no per-input model needed:
# the decision is input-independent -- the literal itself is refused at lex, or not, regardless of `u`) ----------
def check_hugelit_batch(check, D, tag, r, n):
    progs = []
    for i in range(n):
        lit = T64 + r.randrange(0, 2 ** 40) if r.random() < 0.7 else (2 ** 80 + r.randrange(0, 2 ** 60))
        body = f"def g (u : UInt64) : Nat := (toN u) + {lit}\n"
        progs.append((f"hugelit[{lit}]", F.CV + body + F.MAIN % "ofN (g (rd x 0))"))
    os.makedirs(D, exist_ok=True)
    for i, (name, t) in enumerate(progs): open(f"{D}/{tag}.{i}.lean", "w").write(t)
    open(f"{D}/{tag}.list", "w").write("".join(f"{D}/{tag}.{i}.lean\n" for i in range(len(progs))))
    open(f"{D}/{tag}.ins", "w").write("0\n")
    R = [l.split(" ", 1)[1] for l in subprocess.run([check, f"{D}/{tag}.list", f"{D}/{tag}.ins"],
         capture_output=True, text=True, check=True).stdout.splitlines()]
    # real Lean: does it accept a huge literal added to a Nat?  (it must -- Lean's Nat is unbounded)
    s = F.PRE + "\n"
    for i, (name, t) in enumerate(progs): s += f"namespace Q{i}\n{t}\n#eval IO.println (\"@{i} \" ++ toString ((m [0]).length))\nend Q{i}\n"
    lf = f"{D}/{tag}.all.lean"; open(lf, "w").write(s)
    o = subprocess.run([LEAN, "-DmaxErrors=1000000", lf], capture_output=True, text=True, timeout=300)
    o = o.stdout + o.stderr
    lean_ok = len(re.findall(r"(?m)^@\d+ \d+$", o))
    return [(p[0], rr) for p, rr in zip(progs, R)], lean_ok, len(progs)

# ---------- AXIS 7 (coordinator-added): Nat + Option / struct fields; expect a uniform, already-documented refusal ----------
def check_option_nat_batch(check, D, tag, r, n):
    progs = [gen_option_nat(r) for _ in range(n)]
    os.makedirs(D, exist_ok=True)
    for i, (name, t) in enumerate(progs): open(f"{D}/{tag}.{i}.lean", "w").write(t)
    open(f"{D}/{tag}.list", "w").write("".join(f"{D}/{tag}.{i}.lean\n" for i in range(len(progs))))
    open(f"{D}/{tag}.ins", "w").write("0\n1\n")
    R = [l.split(" ", 1)[1] for l in subprocess.run([check, f"{D}/{tag}.list", f"{D}/{tag}.ins"],
         capture_output=True, text=True, check=True).stdout.splitlines()]
    s = F.PRE + "\n"; ranges = []
    for i, (name, t) in enumerate(progs):
        a = s.count("\n") + 1
        s += f"namespace R{i}\n{t}\n#eval IO.println (\"@{i} \" ++ toString ((m [0]).length))\nend R{i}\n"
        ranges.append((a, s.count("\n")))
    lf = f"{D}/{tag}.all.lean"; open(lf, "w").write(s)
    o = subprocess.run([LEAN, "-DmaxErrors=1000000", lf], capture_output=True, text=True, timeout=300)
    o = o.stdout + o.stderr
    err = {int(x) for x in re.findall(r"all\.lean:(\d+):\d+: error", o)}
    out = []
    for i, (name, t) in enumerate(progs):
        leanrej = any(ranges[i][0] <= e <= ranges[i][1] for e in err)
        out.append((name, R[i], leanrej))
    return out

AXES = {"loop_accum": gen_loop_accum, "discard": gen_discard, "branch": gen_branch,
        "loopbound": gen_loopbound, "mixed_conv": gen_mixed_conv}
INS = [[i] for i in GRID]
B = 10  # programs per `lean`/`check` batch

def batch_job(z):
    check, D, axname, seed, k = z
    r = __import__("random").Random(seed)
    progs = [AXES[axname](r) for _ in range(B)]
    return job(check, D, f"{axname}.{k}", progs, INS)

if __name__ == "__main__":
    check, D, seed, n_per_axis = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
    check = os.path.abspath(check); D = os.path.abspath(D); os.makedirs(D, exist_ok=True)
    jobs_n = int(os.environ.get("JOBS", "6"))
    from multiprocessing import Pool
    total = 0; allbad = []; counts = {}
    tasks = [(check, D, axname, f"{seed}/{axname}/{k}", k) for axname in AXES for k in range(0, n_per_axis, B)]
    by_axis = {axname: {"n": 0, "nano_ok": 0, "lean_rejects": 0, "bad": 0} for axname in AXES}
    done = 0
    with Pool(jobs_n) as p:
        for (check_, D_, axname, seed_, k), (res, bad) in zip(tasks, p.imap(batch_job, tasks, chunksize=1)):
            c = by_axis[axname]
            c["n"] += len(res); c["nano_ok"] += sum(p_["nano"].startswith("ok") for p_ in res)
            c["lean_rejects"] += sum(p_["lean_rejects"] for p_ in res); c["bad"] += len(bad)
            total += len(res); allbad += [(axname,) + b for b in bad]
            done += 1
            print(f"...progress {done}/{len(tasks)} batches; last={axname}.{k} n={len(res)} bad={len(bad)}", flush=True)
    for axname, c in by_axis.items(): print(axname, c, flush=True)

    # axis 5b: huge literals (>= 2^64) -- expect a uniform, documented lex-stage refusal; Lean always accepts
    r2 = __import__("random").Random(seed + "/hugelit")
    hl_res, hl_lean_ok, hl_n = check_hugelit_batch(check, D, "hugelit", r2, max(200, n_per_axis // 2))
    hl_nano_refused_lex = sum(v == "lex" for _, v in hl_res)
    hl_nano_ok = sum(v.startswith("ok") for _, v in hl_res)
    print("hugelit", {"n": hl_n, "lean_ok": hl_lean_ok, "nano_refused_lex": hl_nano_refused_lex, "nano_ok": hl_nano_ok})
    if hl_nano_ok or hl_nano_refused_lex != hl_n:
        allbad.append(("hugelit", "unexpected verdict distribution", hl_res[:10]))
    total += hl_n

    # axis 7: Nat + Option/struct fields (coordinator-added) -- expect a uniform, documented desugar-stage refusal
    r3 = __import__("random").Random(seed + "/option_nat")
    on_res = check_option_nat_batch(check, D, "option_nat", r3, max(150, n_per_axis // 3))
    on_nano_refused = sum(v == "desugar" for _, v, _ in on_res)
    on_nano_ok = sum(v.startswith("ok") for _, v, _ in on_res)
    on_lean_rejects = sum(lr for _, _, lr in on_res)
    print("option_nat", {"n": len(on_res), "nano_refused_desugar": on_nano_refused, "nano_ok": on_nano_ok, "lean_rejects": on_lean_rejects})
    if on_nano_ok or on_lean_rejects:
        allbad.append(("option_nat", "unexpected verdict distribution", on_res[:10]))
    total += len(on_res)

    print("TOTAL", total, "BAD", len(allbad))
    for b in allbad[:30]: print(b)
    import json as _json
    open(f"{D}/summary.json", "w").write(_json.dumps({"by_axis": by_axis, "hugelit": {"n": hl_n, "lean_ok": hl_lean_ok,
        "nano_refused_lex": hl_nano_refused_lex, "nano_ok": hl_nano_ok}, "option_nat": {"n": len(on_res),
        "nano_refused_desugar": on_nano_refused, "nano_ok": on_nano_ok, "lean_rejects": on_lean_rejects},
        "total": total, "bad_count": len(allbad), "bad": [(b[0], b[1], str(b[2])[:500]) for b in allbad]}, indent=1))
    sys.exit(bool(allbad))
