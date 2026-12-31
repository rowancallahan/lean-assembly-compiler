#!/usr/bin/env bash
# texts/run.sh OUTDIR : constant texts and characters (Testing/notes/TEXTS.md) in nano's front end and in the compiler B2.bin, against real Lean.  UNPROVEN test glue.
# texts.py: programs, verdict and values; stray.py: words where a declaration must stand; equal.py: Lean's kernel proves per program that the hidden defs compute what `puts` does, and (SABOTAGE) no longer with one letter changed; plant.py: planted mistakes.
set -euo pipefail
O=$(mkdir -p "$1" && cd "$1" && pwd); H=$(cd "$(dirname "$0")" && pwd); R=$(cd "$H/../../.." && pwd); cd "$R"
mkdir -p "$O/check"; cp lean-toolchain "$O/check/"
printf 'name = "check"\nmoreLeanArgs = ["--tstack=400000"]\n[[lean_lib]]\nname = "Src"\nsrcDir = "%s"\nroots = ["Nano.Parser.NumSpec"]\nglobs = ["Nano.+", "Spec.+"]\n[[lean_exe]]\nname = "check"\nsrcDir = "%s"\nroot = "check"\n' "$R" "$R/Testing/nano/v2self/numrule" > "$O/check/lakefile.toml"
( cd "$O/check" && lake build check > build.log 2>&1 ) || { tail -20 "$O/check/build.log"; exit 1; }
gcc -O2 -o "$O/nanorun" Testing/nano/v2self/run/nanorun.c
python3 "$H/texts.py" "$O/check/.lake/build/bin/check" "$O/t" "$O/nanorun" Testing/nano/v2self/B2.bin
python3 "$H/stray.py" "$O/check/.lake/build/bin/check" "$O/s"
( cd Main && lake build Nano.Lexer.DsSpec Nano.Lexer.NlSpec > "$O/dsspec.log" 2>&1 ) || { tail -20 "$O/dsspec.log"; exit 1; }
python3 "$H/equal.py" "$O/eq"; SABOTAGE=1 python3 "$H/equal.py" "$O/eqs"
python3 "$H/plant.py" "$O"
echo "texts: OK"
