#!/usr/bin/env bash
# crossnative/run.sh OUTDIR [SEED] : `Nat`, structures, enums, `Bool` and `Buf` fields together (cross.py) against REAL Lean, against the rules, and in the binary B2.bin.  UNPROVEN test glue.
# N programs (1500; about 6 min), then three planted mistakes that cross.py must find:
#   nat   (parser)       a Nat is accepted as a UInt64: the term writer refuses the program, which the test reports
#   word  (types stage)  a UInt64 is accepted where an enum is expected: Lean refuses the program
#   ctor  (types stage)  the third constructor gets the number of the first: a wrong value
set -euo pipefail
O=$(mkdir -p "$1" && cd "$1" && pwd); SEED=${2:-1}; H=$(cd "$(dirname "$0")" && pwd); R=$(cd "$H/../../.." && pwd); C=.lake/build/bin/check
pkg() { # pkg DIR SRC
  cp "$R/lean-toolchain" "$1/"
  printf 'name = "check"\nmoreLeanArgs = ["--tstack=400000"]\n[[lean_lib]]\nname = "Src"\nsrcDir = "%s"\nroots = ["Nano.Parser.NumSpec"]\nglobs = ["Nano.+", "Spec.+"]\n[[lean_exe]]\nname = "check"\nsrcDir = "%s"\nroot = "check"\n' "$2" "$R/Testing/nano/v2self/numrule" > "$1/lakefile.toml"
  ( cd "$1" && lake build check > build.log 2>&1 ) || { grep -A12 error "$1/build.log" | head -40; exit 1; }; }
rm -rf "$O/ck" "$O/run" "$O"/plant_*; mkdir -p "$O/ck"; pkg "$O/ck" "$R"; gcc -O2 -o "$O/nanorun" "$R/Testing/nano/v2self/run/nanorun.c"
python3 "$H/cross.py" "$O/ck/$C" "$O/nanorun" "$O/run" "$SEED" "${N:-1500}" > "$O/run.out" 2>&1 || { head -80 "$O/run.out"; echo "crossnative: FAILED"; exit 1; }
cat "$O/run.out"
plant() { # plant NAME FILE OLD NEW FINDING
  local d="$O/plant_$1"; mkdir -p "$d/src"; cp -r "$R/Nano" "$R/Spec" "$d/src/"; cp -r "$O/ck/.lake" "$d/"
  python3 - "$d/src/$2" "$3" "$4" <<'P'
import sys
p, a, b = sys.argv[1:]; s = open(p).read(); assert s.count(a) == 1, f'the planted mistake no longer fits the rule: {a}'; open(p, 'w').write(s.replace(a, b))
P
  pkg "$d" "$d/src"
  if RULES=1 SHOW=0 python3 "$H/cross.py" "$d/$C" - "$d/run" "$SEED" 1000 > "$d/out" 2>&1; then echo "FAIL: cross.py does not find the planted mistake $1"; exit 1; fi
  grep "^findings" "$d/out" | grep -q "'$5': [1-9]" || { echo "FAIL: planted mistake $1: another result than '$5'"; tail -5 "$d/out"; exit 1; }
  echo "== planted mistake $1: $(grep '^findings' "$d/out")"; rm -rf "$d/src" "$d/.lake"; }
plant nat Nano/Parser/ParSpec.lean '  | .sh s, .s t => s == t' '  | .sh s, .s t => s == t || (s == .uw && t == .nt)' 'THE TERM WRITER REFUSES WHAT THE PARSER ACCEPTS'
plant word Nano/Lexer/TypSpec.lean 'if want s ≠ 0 ∧ norm (want s) ≠ norm t then none else' 'if want s ≠ 0 ∧ norm (want s) ≠ norm t ∧ norm t ≠ 1 then none else' 'LEAN REJECTS'
plant ctor Nano/Lexer/TypSpec.lean 'LexSpec.le8 i ++ [7, 7]' 'LexSpec.le8 (i % 2) ++ [7, 7]' 'WRONG VALUE'
echo "crossnative: OK"
