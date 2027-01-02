#!/usr/bin/env bash
# headline_pin.sh [--pin | --pin-defs] "LAKE" MODULE[,MODULE..] THEOREM.. : what the headline theorems SAY.  Run in the package of LAKE (Main/ or the root).
# 1. FAILS unless the elaborated statement of each theorem is the one in headline_statements.txt.  Why: `#print axioms` and leanchecker do not see
#    a new hypothesis (`(h : False)` makes any theorem provable without an axiom).  Per theorem: a hash of the type as a term, the type with full names.
# 2. REPORTS, never fails: the definitions under the statements that differ from headline_defs.txt (every constant a statement reaches through types and
#    values, a theorem by its statement only; one hash per constant of this repo, one per package for Lean, con-leche and the machine models).
# --pin: rewrite the statements of these theorems, ONLY after the owner approved the change.  --pin-defs: record the definitions (with every batch).
set -euo pipefail
P=check; case $1 in --pin) P=pin; shift;; --pin-defs) P=defs; shift;; esac
H=$(cd "$(dirname "$0")" && pwd); L=$1 M=$2; shift 2; [ $# -gt 0 ] || { echo "headline_pin: no theorem given"; exit 1; }
case $M in OnRv) G=r;; OnArm) G=d;; OnX86) G=x;; *RV) G=R;; *DM) G=D;; *X86) G=X;; *) G=J;; esac   # the target: a definition's line says which targets reach it
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
{ echo "import Lean.Elab.Command"; for m in ${M//,/ }; do echo "import $m"; done
  for o in "pp.fullNames true" "pp.funBinderTypes true" "pp.piBinderTypes true" "pp.deepTerms true" "pp.maxSteps 1000000"; do echo "set_option $o"; done
  echo "open Lean Meta Elab Command in"; echo "run_cmd liftTermElabM do"; echo "  let names : List Name := [$(printf '`%s, ' "$@" | sed 's/, $//')]"
  cat <<'LEAN'
  let env ← getEnv
  let mut todoQ : Array Name := #[]
  for n in names do
    let some (.thmInfo c) := env.find? n | throwError "{n} is not a theorem"
    IO.println s!"## {n} {c.type.hash}\n{(← ppExpr c.type).pretty 150}"
    todoQ := todoQ ++ c.type.getUsedConstants
  let ours : List Name := [`Spec, `Nano, `Bridge, `Main, `Joint, `JointLean, `JointAccept, `CleanStop, `Proven, `Arm, `X86K, `X86]
  let mut seen : Std.HashSet Name := {}
  let mut pk : Std.HashMap Name (UInt64 × Nat) := {}
  while h : todoQ.size > 0 do
    let x := todoQ[todoQ.size - 1]; todoQ := todoQ.pop
    if seen.contains x then continue
    seen := seen.insert x
    let some ci := env.find? x | throwError "{x}: unknown"
    let m := env.header.moduleNames[(env.getModuleIdxFor? x).get!.toNat]!.getRoot
    let val := if ci matches .thmInfo _ then none else ci.value? (allowOpaque := true)
    let ctors := if let .inductInfo i := ci then i.ctors else []
    let hash := mixHash (mixHash ci.type.hash ((val.map Expr.hash).getD 7)) (hash (toString ctors))
    if ours.contains m then IO.println s!"@@ {x} {hash}"
    else let (a, k) := pk.getD m (0, 0); pk := pk.insert m (a + mixHash (toString x).hash hash, k + 1)   -- a sum: the order does not matter
    unless [`Init, `Std, `Lean].contains m do
      todoQ := todoQ ++ ci.type.getUsedConstants ++ (val.map (·.getUsedConstants)).getD #[] ++ ctors.toArray
  for (m, a, k) in pk.toList do IO.println s!"@@ package:{m} {a}/{k}"
LEAN
} > "$T/Pin.lean"
$L env lean "$T/Pin.lean" > "$T/now.txt" || { grep -v '^@@' "$T/now.txt"; echo "headline_pin: the statements of $M cannot be printed"; exit 1; }
python3 - "$P" "$H" "$T/now.txt" "$G" "$@" <<'PY'
import os, re, sys
mode, H, now, G, names = *sys.argv[1:5], sys.argv[5:]; F, D = f"{H}/headline_statements.txt", f"{H}/headline_defs.txt"
def blocks(t): return {b.split(" ", 1)[0]: b.rstrip("\n") for b in re.split(r"^## ", t, flags=re.M)[1:]}
t = open(now).read(); n = blocks("".join(l + "\n" for l in t.split("\n") if not l.startswith("@@ "))); assert list(n) == names, f"printed {list(n)}, asked for {names}"
d = dict(l[3:].rsplit(" ", 1) for l in t.split("\n") if l.startswith("@@ ")); assert len(d) > 100, f"only {len(d)} definitions reached"
o = blocks(open(F).read()) if os.path.exists(F) else {}
if mode == "pin":
    o.update(n); open(F, "w").write("CHANGE ONLY WITH THE OWNER'S APPROVAL: what the headline theorems and their companions say, as Lean elaborates them (headline_pin.sh)\n\n" + "".join(f"## {o[k]}\n\n" for k in sorted(o)))
    print(f"pinned {len(n)} statements")
rec = {}   # (name, hash) -> the targets
for l in (open(D).read().split("\n")[1:-1] if os.path.exists(D) else []): k, h, g = l.rsplit(" ", 2); rec[k, h] = g
if mode != "check":
    rec = {k: g.replace(G, "") for k, g in rec.items()}
    for k in d.items(): rec[k] = "".join(sorted(rec.get(k, "") + G))
    open(D, "w").write("definitions under the headline statements: name, hash, targets that reach it (J joint, R RISC-V, D ARM, X x86-64; r d x: Testing/membound); headline_pin.sh --pin-defs\n" + "".join(f"{k} {h} {g}\n" for (k, h), g in sorted(rec.items()) if g))
    print(f"recorded {len(d)} definitions"); sys.exit()
bad = [k for k in names if o.get(k) != n[k]]
for k in bad: print(f"STATEMENT CHANGED {k}\n--- pinned\n{o.get(k, '(none)')}\n--- now\n{n[k]}")
if bad: print(f"headline_pin: {len(bad)} of {len(names)} statements are not the pinned ones: {' '.join(bad)}"); sys.exit(1)
was = {k: h for (k, h), g in rec.items() if G in g}; ch = sorted(k for k in d if k in was and was[k] != d[k]); new = sorted(d.keys() - was.keys()); gone = sorted(was.keys() - d.keys())
own = lambda l: sorted({re.sub(r"(\._\w+|\.match_\d+|\.(rec|recOn|casesOn|noConfusion\w*|ctorIdx|below|brecOn))+$", "", k) for k in l}, key=lambda k: (k.startswith("C."), k))   # without the names Lean makes; C's own code last
for w, l in (("changed", own(ch)), ("new", own(new)), ("gone", own(gone))):
    if l: print(f"REPORT definitions under the headline, {w} since headline_defs.txt: {len(l)}: {' '.join(l[:40])}{' ..' if len(l) > 40 else ''}")
print(f"headline_pin: {len(names)} statements as pinned; {len(d)} definitions under them: {len(ch)} changed, {len(new)} new, {len(gone)} gone since headline_defs.txt")
PY
