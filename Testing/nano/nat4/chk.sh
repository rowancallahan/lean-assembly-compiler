#!/usr/bin/env bash
# chk.sh DIR: nano's reference front end (numrule/check.lean) alone, for a checkout DIR: DIR/chk/.lake/build/bin/check.  About 2 minutes, no proofs.
set -euo pipefail
export PATH=$HOME/.elan/bin:$PATH; D=$(cd "$1" && pwd); mkdir -p "$D/chk"; cp "$D/lean-toolchain" "$D/chk/"
printf 'name = "chk"\nmoreLeanArgs = ["--tstack=400000"]\n[[lean_lib]]\nname = "Src"\nsrcDir = "%s"\nroots = ["Nano.Parser.NumSpec"]\nglobs = ["Nano.+", "Spec.+"]\n[[lean_exe]]\nname = "check"\nsrcDir = "%s/Testing/nano/v2self/numrule"\nroot = "check"\n' "$D" "$D" > "$D/chk/lakefile.toml"
cd "$D/chk"; lake build check
