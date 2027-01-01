#!/usr/bin/env python3
"""rflcheck.py OUTDIR FILE..: one program (the FILEs concatenated, as nano compiles it). Writes OUTDIR/Check.lean and checks it.
Prints one line per def (how it was checked) and the program's result."""
import os, re, subprocess, sys, time

here = os.path.dirname(os.path.abspath(__file__))

def lean(file, *a):
    p = subprocess.run(["lake", "env", "lean", "-M", os.environ.get("RFL_MB", "5000"), "-DmaxRecDepth=100000", "-DmaxHeartbeats=2000000", *a, file],
                       cwd=here, capture_output=True, text=True, timeout=int(os.environ.get("RFL_TIMEOUT", "600")))
    return p.returncode, p.stdout + p.stderr

def main(out, files):
    os.makedirs(out, exist_ok=True)
    for f in ("Gen.out", "Check.lean", "error.log", "first_error.log"):
        if os.path.exists(os.path.join(out, f)):
            os.remove(os.path.join(out, f))
    out = os.path.abspath(out)
    text = b"".join(open(f, "rb").read() for f in files)
    src = text.decode()
    assert not re.search(r"^import ", src, re.M), "a nano text has no import"
    open(out + "/text.nano", "wb").write(text)
    head = "import Sound\nimport Nano.Main.Prelude\nset_option autoImplicit false\nset_option linter.all false\nnamespace User\n" + src + "\n"
    open(out + "/user.lean", "w").write(head)
    open(out + "/Stub.lean", "w").write(head.replace("import Sound\n", "import Gen\n") +
        f'rfl_gen "{out}/text.nano" "{out}/Gen.out" "{out}/user.lean"\n')
    t0 = time.time()
    rc, log = lean(out + "/Stub.lean")
    if rc != 0 or not os.path.exists(out + "/Gen.out"):
        print(log[:3000]); print("RESULT not_generated"); return 1
    gen = open(out + "/Gen.out").read() + "\nend User\n"
    defs = [l.split() for l in log.splitlines() if re.match(r"^\d+ «", l)]
    user = {int(i): u for i, _, _, u in defs}
    how = {int(i): "rfl" for i, _, _, _ in defs}
    kind = {int(i): k for i, _, k, _ in defs}
    print(f"generated in {time.time() - t0:.1f} s")
    while True:
        s = gen
        for i in how:
            s = re.sub(rf"CHECK_{i}\b", lambda _: tactic(i, how[i], user[i]), s)
        open(out + "/Check.lean", "w").write(s)
        t0 = time.time()
        rc, log = lean(out + "/Check.lean")
        secs = time.time() - t0
        bad = set()
        for m in re.finditer(r"Check\.lean:(\d+):\d+: error", log):
            line = int(m.group(1))
            lines = s.split("\n")[:line]
            th = next((l for l in reversed(lines) if l.startswith(("theorem ", "def ", "#eval"))), "")
            mm = re.match(r"theorem (?:same|zero|step)_(\d+)", th)
            if re.match(r"theorem def_", th):
                continue
            if mm is None and "#eval" in th:
                print("RESULT table_differs"); return 1
            if mm is None:
                print(log[:3000]); print("RESULT generated_file_wrong"); return 1
            bad.add(int(mm.group(1)))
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
    for i, n, k, u in defs:
        print(f"  {n[1:-1]:20} {k:7} {how[int(i)]}{'' if u != '-' else ' (no Lean def of this type)'}")
    ok = rc == 0
    worst = "failed" if not ok else "split" if "split" in how.values() else "unfold" if "unfold" in how.values() else "rfl"
    print(f"RESULT {worst} check_seconds {secs:.1f} defs {len(defs)}")
    if not ok:
        open(out + "/error.log", "w").write(log)
    return 0 if ok else 1

def tactic(i, how, user):
    if how == "rfl":      # Lean's definitional equality
        return "exact rfl"
    if how == "failed":
        return 'fail "not checked"'
    if how == "unfold":   # first the Lean def's own equation, on the right side only
        u = "" if user == "-" else f"conv => rhs; rw [{user}.eq_def]\n  "
        return u + "exact rfl"
    return f"rfl_recipe [d_{i}{'' if user == '-' else ', ' + user}]"

if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2:]))
