#!/usr/bin/env bash
# build.sh DIR: the trial rules of the cases (trial.patch: only rule files, no proofs, nothing for the compiler) over commit 86458bf0c in a new checkout DIR; the reference front end with them: DIR/chk/.lake/build/bin/check.  UNPROVEN, a trial.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); D=$1; export PATH=$HOME/.elan/bin:$PATH
git -C "$H" worktree add -q --detach "$D" 86458bf0c; D=$(cd "$D" && pwd); git -C "$D" apply "$H/trial.patch"; mkdir -p "$D/chk"; cp "$D/lean-toolchain" "$D/chk/"
printf 'name = "cases"\nmoreLeanArgs = ["--tstack=400000"]\n[[lean_lib]]\nname = "Src"\nsrcDir = "%s"\nroots = ["Nano.Parser.NumSpec"]\nglobs = ["Nano.+", "Spec.+"]\n[[lean_exe]]\nname = "check"\nsrcDir = "%s/Testing/nano/v2self/numrule"\nroot = "check"\n' "$D" "$D" > "$D/chk/lakefile.toml"
cd "$D/chk"; lake build check
