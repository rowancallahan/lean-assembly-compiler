#!/usr/bin/env bash
# lists/run.sh OUTDIR [SEED]: definitions that take a list apart, `[]` and `b :: t` (Testing/notes/LISTS.md).  UNPROVEN test glue.
# 1. the stage's code against its rules, word for word, on the programs of 2 (lstcode.lean); 2. the rules against Lean: cases.txt and 600 random programs, verdicts and values (both.py, fuzz.py);
# 3. the machine code against Lean: programs/ up to 1 MiB of input, cases.txt, 300 random programs; out of memory and compiled without frees must be 0 (bin.py); 4. planted mistakes (plant.py)
set -euo pipefail
O=$(mkdir -p "$1" && cd "$1" && pwd); SEED=${2:-1}; H=$(cd "$(dirname "$0")" && pwd); cd "$H/../../.."; R=$PWD; export PATH=$HOME/.elan/bin:$PATH
mkdir -p "$O/pkg"; cp lean-toolchain "$O/pkg/"
exe() { printf '[[lean_exe]]\nname = "%s"\nsrcDir = "%s"\nroot = "%s"\n' "$1" "$2" "$1"; }
{ printf 'name = "lists"\nmoreLeanArgs = ["--tstack=400000"]\n[[lean_lib]]\nname = "Src"\nsrcDir = "%s"\nroots = ["Nano.Parser.NumSpec"]\nglobs = ["Nano.+", "Spec.+"]\n' "$R"
  exe check "$R/Testing/nano/v2self/numrule"; exe lstcode "$H"; exe bldcode "$H/building"; test -f "$H/lstcode.lean"; } > "$O/pkg/lakefile.toml"
( cd "$O/pkg" && lake build check lstcode bldcode > build.log 2>&1 ) || { tail -20 "$O/pkg/build.log"; exit 1; }
B="$O/pkg/.lake/build/bin"
python3 "$H/both.py" "$B/check" "$O/cases" "$H/cases.txt"
python3 "$H/fuzz.py" "$B/check" "$O/fuzz" 600 "$SEED" | tail -1
cat "$O/cases/list" "$O/fuzz/list" > "$O/list"; "$B/lstcode" "$O/list" > "$O/code.out"
[ "$(grep -c DIFFERENT "$O/code.out" || true)" = 0 ]; [ "$(grep -c 'same$' "$O/code.out")" -gt 300 ]; echo "code = rules, word for word: $(wc -l < "$O/code.out") programs"
python3 Testing/nano/memory/free/build.py "$O/free"
python3 "$H/bin.py" "$O/free" "$O/bin" 300 "$SEED"
python3 "$H/plant.py" "$O/plant"
# 5. lists that are BUILT (building/): the same four
python3 "$H/building/rules.py" "$B/check" "$O/built" 900 "$SEED" | tail -1
"$B/bldcode" "$O/built/list" > "$O/built.out"; [ "$(grep -c DIFFERENT "$O/built.out" || true)" = 0 ]; [ "$(grep -c 'rewritten$' "$O/built.out")" -gt 300 ]; echo "building, code = rules, word for word: $(wc -l < "$O/built.out") programs"
python3 "$H/building/machine.py" "$O/free" "$O/built" 600 "$SEED"
python3 "$H/building/pairs.py" "$B/check" "$O/free" "$O/pairs"          # each form with each older feature
if [ "$(uname -m)" = x86_64 ] && command -v qemu-aarch64 aarch64-linux-gnu-gcc > /dev/null; then python3 "$H/building/targets.py" "$O/free" "$O/pairs" 300 "$SEED"; else echo "SKIP targets.py: needs an x86-64 host, qemu-aarch64 and aarch64-linux-gnu-gcc"; fi
python3 "$H/building/bldplant.py" "$O/bldplant"
python3 "$H/building/people.py" "$B/check" "$O/free" "$O/people" | tail -1
# 6. UInt8 as a type (uint8/, Testing/notes/UINT8.md): rules against Lean, machine code against Lean, code takes what the rules take, planted mistakes
python3 "$H/uint8/fuzz.py" "$B/check" "$O/u8" 900 "$SEED" | tail -1
python3 "$H/uint8/machine.py" "$B/check" "$O/free" "$O/u8m" 600 "$SEED" | tail -1
python3 "$H/uint8/plant.py" "$R" "$O/u8plant"
echo "lists: OK"
