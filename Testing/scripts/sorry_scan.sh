#!/usr/bin/env bash
# sorryAx scan: every constant DEFINED in the given lake libraries' modules (default: the default targets
# and Nano.Main.REVIEW) whose type or value reaches `sorryAx`, transitively through any constant (also outside the
# libraries).  `#print axioms` checks only named theorems; this catches a module that admitted goals during error
# recovery, an auxiliary definition, or a `decreasing_by` that fell back to `sorry`.  Also lists every `axiom`
# declaration the modules reach (expected: the RISC-V model's platform/float opaques only).
# usage: Testing/scripts/sorry_scan.sh [LIB ...]   (after the libraries are built; prints, exits 1 if any sorryAx)
#   SCAN_DIR=bridge (or Main): scan the libraries of that package instead of the root's.  SCAN_ROOT=Bridge: also every imported module Bridge.*, not only the libraries' roots.
#   SCAN_ONLY / SCAN_EXCLUDE: Python regexes on module names.  Modules that cannot be imported together (Cert and
#   CertArm both define `Cert.*`) are scanned in two runs:  SCAN_EXCLUDE=CertArm …  then  SCAN_ONLY=CertArm …
set -euo pipefail
cd "$(dirname "$0")/../../${SCAN_DIR:-.}"
export PATH=$HOME/.elan/bin:$PATH
T=$(mktemp -d)
python3 - "$T/mods.txt" "$@" <<'PY'
import sys, tomllib, glob, os
out, libs = sys.argv[1], sys.argv[2:]
cfg = tomllib.load(open("lakefile.toml", "rb"))
L = {l["name"]: l for l in cfg["lean_lib"]}
libs = libs or cfg["defaultTargets"]
mods = {"Nano.Main.REVIEW"} if not sys.argv[2:] and not os.environ.get("SCAN_DIR") else set()
files = {f[:-5].replace("/", "."): f for f in glob.glob("**/*.lean", recursive=True) if not f.startswith((".lake/", "Testing/", "Arm/"))}
for n in libs:
    l = L[n]; src = l.get("srcDir", ".")
    if src != ".": files.update({f[len(src) + 1:-5].replace("/", "."): f for f in glob.glob(src + "/**/*.lean", recursive=True) if "/.lake/" not in f})
    for r in l.get("roots", []): mods.add(r)
    for g in l.get("globs", []):
        if g.endswith(".+"): mods |= {m for m in files if m == g[:-2] or m.startswith(g[:-2] + ".")}
        else: mods.add(g)
import re
if os.environ.get("SCAN_ONLY"): mods = {m for m in mods if re.search(os.environ["SCAN_ONLY"], m)}
if os.environ.get("SCAN_EXCLUDE"): mods = {m for m in mods if not re.search(os.environ["SCAN_EXCLUDE"], m)}
assert mods, "no module selected"
missing = [m for m in mods if m not in files]
assert not missing, missing
open(out, "w").write("\n".join(sorted(mods)) + "\n")
print(len(mods), "modules from", libs, file=sys.stderr)
PY
{ echo 'import Lean.Elab.Command'; sed 's/^/import /' "$T/mods.txt"; cat <<'LEAN'
open Lean in
run_cmd do
  let env ← getEnv
  let mods : Std.HashSet Name := (← IO.FS.lines (← IO.getEnv "SCAN_MODS").get!).foldl (fun s l => s.insert l.toName) {}
  let pre := ((← IO.getEnv "SCAN_ROOT").getD "").toName
  let mods := env.header.moduleNames.foldl (fun s m => if m.getRoot == pre then s.insert m else s) mods
  -- every constant reachable from ours is visited once; a hit is a visited constant that names sorryAx directly
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[]
  let mut total := 0
  for (n, _) in env.constants.map₁ do
    if mods.contains env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]! then
      total := total + 1; seen := seen.insert n; stack := stack.push n
  let mut axs : Std.HashSet Name := {}
  let mut hits : Array (Name × Name) := #[]
  while h : stack.size > 0 do
    let x := stack[stack.size - 1]; stack := stack.pop
    let ci := (env.find? x).get!
    if ci matches .axiomInfo _ then axs := axs.insert x
    for d in ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
      if d == ``sorryAx then hits := hits.push (env.header.moduleNames[(env.getModuleIdxFor? x).get!.toNat]!, x)
      unless seen.contains d do seen := seen.insert d; stack := stack.push d
  unless total > 0 do throwError "no constant scanned"
  IO.println s!"SCANNED {total} constants defined in {mods.size} modules, {seen.size} reached"
  for (m, n) in hits do IO.println s!"SORRYAX {m} {n}"
  IO.println s!"AXIOMS reached: {(axs.toList.map toString).toArray.qsort (· < ·)}"
  IO.println s!"RESULT {if hits.isEmpty then "no sorryAx" else s!"{hits.size} constants use sorryAx"}"
LEAN
} > "$T/Scan.lean"
SCAN_MODS=$T/mods.txt lake env lean "$T/Scan.lean" | tee "$T/out.txt"
grep -qx "RESULT no sorryAx" "$T/out.txt"
