#!/usr/bin/env bash
# enumnative/run.sh OUTDIR [SEED] : enums and `Bool` in nano's front end (Testing/notes/ENUM_DESIGN.md, BOOL_DESIGN.md) against REAL Lean, against its rules, and in the binary B2.bin.  UNPROVEN test glue.
# cases.py (one program per rule and trap), names.py (binders whose name also means something else), mut.py (random changes), grid.py (every combination; EVERY=n: every n-th), values.py (every type of value in every place, named or not, read or not), then the same for `Bool` (../boolnative: cases.py, mut.py, real.py), for `==` with `deriving` (../enumeq: cases.py, mix.py: with the short forms of structures, mut.py, grid.py; clash.py: names that `deriving` makes), then binary.py on all their texts; many.py: up to 256 constructors, 128 texts and 105 KB of text.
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
run values env EVERY="${EVERY:-7}" python3 "$H/values.py" "$CH" "$O/values"
run bcases python3 "$H/../boolnative/cases.py" "$CH" "$O/bcases"
run bmut python3 "$H/mut.py" "$CH" "$O/bmut" "$SEED" "${MUT:-2000}" "$H/../boolnative"
run ecases python3 "$H/../enumeq/cases.py" "$CH" "$O/ecases"
run emix python3 "$H/../enumeq/mix.py" "$CH" "$O/emix"
run emut python3 "$H/mut.py" "$CH" "$O/emut" "$SEED" "${MUT:-2000}" "$H/../enumeq"
run egrid env EVERY="$((3 * ${EVERY:-7}))" python3 "$H/../enumeq/grid.py" "$CH" "$O/egrid"
run clash python3 "$H/../enumeq/clash.py" "$O/nanorun" "$O/clash"
run breal python3 "$H/../boolnative/real.py" "$CH" "$O/breal" "${EVERY:-7}"
for d in cases names mut grid bcases bmut ecases emix emut egrid breal/facts breal/names breal/grid; do echo "== binary: $d"; python3 "$H/binary.py" "$CH" "$CO" "$O/nanorun" "$O/$d"; done
run many python3 "$H/many.py" "$CH" "$O/many" "$O/nanorun" Testing/nano/v2self/B2.bin "$SEED"
echo "enumnative: OK"
