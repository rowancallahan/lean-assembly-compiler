#!/usr/bin/env python3
"""rflcheck.py [--computed] [--lean LEAN] OUTDIR FILE..: one program (the FILEs concatenated, as nano compiles it). Writes OUTDIR/Check.lean and checks it.
Prints one line per def (how it was checked) and the program's result.
The kernel proves `emitXs src = .ok table`, and Check.lean ends in `full : Trial.CodeComputes src m` without hypotheses.
--computed: `emitXs src = .ok table` is only computed, by `#eval` (faster, less memory); `correct` has it as a hypothesis.
--lean LEAN: the Lean defs come from LEAN, nano reads the FILEs (planted.py)."""
import os, re, subprocess, sys, time

here = os.path.dirname(os.path.abspath(__file__))

def lean(file, *a):
    """`file` with its folder on LEAN_PATH"""
    path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=here, capture_output=True, text=True, check=True).stdout.strip()
    # `lean` itself, not `lake env lean`: a timeout then kills it
    p = subprocess.run(["lean", "-M", os.environ.get("RFL_MB", "13000"), "-DmaxRecDepth=100000", "-DmaxHeartbeats=2000000", *a, file],
                       cwd=here, env=dict(os.environ, LEAN_PATH=os.path.dirname(file) + ":" + path), capture_output=True, text=True, timeout=int(os.environ.get("RFL_TIMEOUT", "900")))
    return p.returncode, p.stdout + p.stderr

def main(out, files, lean_side=None, in_kernel=True):
    os.makedirs(out, exist_ok=True)
    for f in ("Gen.out", "Check.lean", "error.log", "first_error.log"):
        if os.path.exists(os.path.join(out, f)):
            os.remove(os.path.join(out, f))
    out = os.path.abspath(out)
    text = b"".join(open(f, "rb").read() for f in files)
    src = text.decode() if lean_side is None else open(lean_side).read()
    assert not re.search(r"^import ", src, re.M), "a nano text has no import"
    open(out + "/text.nano", "wb").write(text)
    # the program is read by Lean with only the prelude imported: `Gen` imports Lean, whose keywords (`to`, `over`) the program may use as names
    user = ("import Nano.Main.Prelude\nset_option autoImplicit false\nset_option linter.all false\nset_option compiler.extract_closed false\n"
            "namespace User\n" + src + "\nend User\n")
    open(out + "/UserText.lean", "w").write(user)
    head = "import Sound\nimport UserText\nset_option autoImplicit false\nset_option linter.all false\nnamespace User\n"
    open(out + "/user.lean", "w").write(head)
    open(out + "/Stub.lean", "w").write(head.replace("import Sound\n", "import Gen\n") +
        f'rfl_gen "{out}/text.nano" "{out}/Gen.out" "{out}/user.lean"\n')
    rc, log = lean(out + "/UserText.lean", "--root=" + out, "-o", out + "/UserText.olean")
    if rc != 0:
        print(log[:3000]); print("RESULT lean_rejects"); return 1
    t0 = time.time()
    rc, log = lean(out + "/Stub.lean")
    if rc != 0 or not os.path.exists(out + "/Gen.out"):
        print(log[:3000]); print("RESULT not_generated"); return 1
    gen = (open(out + "/Gen.out").read() + "\nend User\n").replace("import Sound\n", "import Sound\nimport Text\n")
    if in_kernel:
        table = re.search(r"^theorem correct \(read : ExprSpec\.emitXs src = \.ok (.*)\) : Trial\.CodeComputes src (\S+) :=$", gen, re.M)
        a = re.search(r"^  Rfl\.correct (.*) src (\S+ same_\d+ \(by decide\)) read$", gen, re.M)
        args = a[1] + " " + a[2]
        gen = gen.removesuffix("\nend User\n") + (
            f'\nrfl_text txt "{out}/text.nano" {table[1]}\n'
            f"theorem reads : ExprSpec.emitXs src = .ok {table[1]} := (show src = txt.src from by decide) ▸ txt.read\n"
            f"theorem computes : ∀ input : List UInt8, input.length < 2 ^ 64 →\n"
            f"    ExprSpec.Ev (ExprSpec.progOf {table[1]}) [.l input] ExprSpec.mainX (.l ({table[2]} input)) :=\n"
            f"  Rfl.computes {args}\n"
            f"theorem full : Trial.CodeComputes src {table[2]} := correct reads\n"
            "#print axioms full\nend User\n")
    defs = [l.split() for l in log.splitlines() if re.match(r"^\d+ «", l)]
    user = {int(i): u for i, _, _, u in defs}
    user = {int(i): u for i, _, _, u in defs}
    kind = {int(i): k for i, _, k, _ in defs}
    # nano's own helper defs, and the maps from a structure to nano's pairs (pushed into the arms of an `if`)
    extra = "".join(f", d_{j}" for j in kind if user[j] == "-") + ", Rfl.Def.fn, Rfl.Fn.curry"
    extra += "".join(f", apply_ite {p}" for p in re.findall(r"^def (pairs_\w+)", gen, re.M))
    how = {(i, part): "rfl" for i in kind for part in (("z", "s") if kind[i] == "loop" else ("",))}  # one per theorem
    print(f"generated in {time.time() - t0:.1f} s")
    while True:
        s = gen
        for (i, part), h in how.items():
            t = tactic(i, h, user[i], kind[i], extra)
            # after `| ` (inside `first`) the tactic's later lines are indented two more
            s = re.sub(rf"(\| )?CHECK_{i}{part}\b", lambda m: m[1] + t.replace("\n  ", "\n    ") if m[1] else t, s)
        open(out + "/Check.lean", "w").write(s)
        t0 = time.time()
        rc, log = lean(out + "/Check.lean")
        secs = time.time() - t0
        bad = set()
        for m in re.finditer(r"Check\.lean:(\d+):\d+: error", log):
            line = int(m.group(1))
            lines = s.split("\n")[:line]
            th = next((l for l in reversed(lines) if l.startswith(("theorem ", "def ", "noncomputable def ", "#eval", "rfl_text "))), "")
            mm = re.match(r"theorem (same|zero|step)_(\d+)", th)
            if re.match(r"(theorem|noncomputable def) (def|loop|holds)_", th) or "theorem correct" in th:
                continue
            if th.startswith("rfl_text "):     # the kernel does not prove `emitXs src = .ok table`
                print(log[:3000]); print("RESULT text_step_failed"); return 1
            if mm is None and "#eval" in th:
                print("RESULT table_differs"); return 1
            if mm is None:
                print(log[:3000]); print("RESULT generated_file_wrong"); return 1
            bad.add((int(mm.group(2)), {"same": "", "zero": "z", "step": "s"}[mm.group(1)]))
        next_how = {"rfl": "unfold", "unfold": "split", "split": "failed"}
        again = [i for i in bad if how[i] != "failed"]
        if not bad and rc != 0:
            print(log[:3000]); print("RESULT generated_file_wrong"); return 1
        if not again:
            break
        for i in again:
            how[i] = next_how[how[i]]
        if any(how[i] == "failed" for i in again):
            open(out + "/first_error.log", "w").write(log)
    level = ["rfl", "unfold", "split", "failed"]
    worst_of = {i: max((h for (j, _), h in how.items() if j == i), key=level.index) for i in kind}
    for i, n, k, u in defs:
        print(f"  {n[1:-1]:20} {k:7} {worst_of[int(i)]}{'' if u != '-' else ' (no Lean def of this type)'}")
    ok = rc == 0
    worst = "failed" if not ok else max(how.values(), key=level.index)
    if ok and in_kernel:
        assert "'User.full' depends on axioms: [propext, Classical.choice, Quot.sound]" in log, log
    print(f"RESULT {worst} check_seconds {secs:.1f} defs {len(defs)}")
    if not ok:
        open(out + "/error.log", "w").write(log)
    return 0 if ok else 1

DEN = ", ".join("Rfl." + n for n in "Def.den Tm.den Args.den PE.den BE.den cmpT beqT bneT Test.mk' Prim.den Var.get Mem.get Fn.app Env.rev".split())

def tactic(i, how, user, kind, extra):
    if how == "rfl":      # Lean's definitional equality
        return "exact rfl"
    if how == "failed":
        return 'fail "not checked"'
    if how == "unfold":   # nano's side computed, and the Lean def's own equation, before the definitional equality
        u = "" if user == "-" else f"(try conv => rhs; rw [{user}.eq_def])\n  "
        f = ", ".join(f"F_{j}" for j in range(1, i + 1)) or "F_0"
        z = f"(try simp (config := {{ implicitDefEqProofs := false }}) only [d_{i}, z_{i}, s_{i}, {f}, {DEN}{extra}])\n  "
        z = z if kind == "loop" else z.replace(f", z_{i}, s_{i}", "")
        return u + z + "all_goals exact rfl"
    return f"rfl_recipe [d_{i}{'' if user == '-' else ', ' + user}]"

if __name__ == "__main__":
    a = sys.argv[1:]
    computed = a[0] == "--computed"
    a = a[computed:]
    lean_side = None
    if a[0] == "--lean":
        lean_side, a = a[1], a[2:]
    sys.exit(main(a[0], a[1:], lean_side, not computed))
