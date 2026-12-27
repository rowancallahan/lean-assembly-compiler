#!/usr/bin/env bash
# build.sh DIR : a lake package in DIR with the prototype on this checkout's Nano modules; prints the path of the program `check`
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); R=$(cd "$H/../../.." && pwd); mkdir -p "$1"; O=$(cd "$1" && pwd)
python3 "$H/gen_parnat.py" "$O/ParNat.lean"; python3 "$H/gen_natsem.py" "$O/NatSem.lean"; cp "$H/NatPass.lean" "$H/check.lean" "$R/lean-toolchain" "$O/"
cat > "$O/lakefile.toml" <<T
name = "nat1"
moreLeanArgs = ["--tstack=400000"]
[[lean_lib]]
name = "Src"
srcDir = "$R"
roots = ["Nano.Expr.ExprSpec"]
globs = ["Nano.+", "Spec.+"]
[[lean_lib]]
name = "Nat1"
roots = ["ParNat", "NatPass", "NatSem"]
[[lean_exe]]
name = "check"
root = "check"
T
cd "$O"; lake build check > build.log 2>&1 || { grep -A12 "error" build.log | head -80; exit 1; }
echo "$O/.lake/build/bin/check"
