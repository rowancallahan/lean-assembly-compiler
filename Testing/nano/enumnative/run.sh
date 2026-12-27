#!/usr/bin/env bash
# enumnative/run.sh OUTDIR [SEED] : enums in nano's front end (Testing/notes/ENUM_DESIGN.md) against REAL Lean, against its rules, and in the binary B2.bin.  UNPROVEN test glue.
# cases.py (one program per rule and trap), names.py (binders whose name also means something else), mut.py (random changes), grid.py (every combination; EVERY=n: every n-th), then binary.py on all their texts.
set -euo pipefail
O=$(mkdir -p "$1" && cd "$1" && pwd); SEED=${2:-1}; H=$(cd "$(dirname "$0")" && pwd); R=$(cd "$H/../../.." && pwd); cd "$R"
pkg() { mkdir -p "$O/$1"; cp lean-toolchain "$O/$1/"
  printf 'name = "%s"\nmoreLeanArgs = ["--tstack=400000"]\n[[lean_lib]]\nname = "Src"\nsrcDir = "%s"\nroots = ["Nano.Parser.NumSpec"]\nglobs = ["Nano.+", "Spec.+"]\n[[lean_exe]]\nname = "%s"\nsrcDir = "%s"\nroot = "%s"\n' "$1" "$R" "$1" "$2" "$1" > "$O/$1/lakefile.toml"
  ( cd "$O/$1" && lake build "$1" > build.log 2>&1 ) || { tail -20 "$O/$1/build.log"; exit 1; }; }
pkg check "$R/Testing/nano/v2self/numrule"
mkdir -p "$O/code"; [ -d "$O/code/.lake" ] || cp -r "$O/check/.lake" "$O/code/"; pkg code "$H"
CH="$O/check/.lake/build/bin/check"; CO="$O/code/.lake/build/bin/code"; gcc -O2 -o "$O/nanorun" Testing/nano/v2self/run/nanorun.c
run() { local n=$1; shift; echo "== $n"; rm -rf "$O/$n"; "$@" > "$O/$n.log" 2>&1 || { tail -30 "$O/$n.log" | cut -c1-600; echo "enumnative: FAILED: $n"; exit 1; }; cut -c1-240 "$O/$n.log" | tail -2; }
run cases python3 "$H/cases.py" "$CH" "$O/cases"
run names python3 "$H/names.py" "$CH" "$O/names"
run mut python3 "$H/mut.py" "$CH" "$O/mut" "$SEED" "${MUT:-2000}"
run grid env EVERY="${EVERY:-7}" python3 "$H/grid.py" "$CH" "$O/grid"
for d in cases names mut grid; do echo "== binary: $d"; python3 "$H/binary.py" "$CH" "$CO" "$O/nanorun" "$O/$d"; done
echo "enumnative: OK"
