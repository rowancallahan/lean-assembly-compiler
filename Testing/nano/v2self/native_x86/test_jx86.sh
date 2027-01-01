#!/usr/bin/env bash
# test_jx86.sh [WORKDIR]: build the J -> x86-64 translator (Testing/x86/X86K/JX86.lean) with B2 and check it natively
# on an x86-64 Linux host (UNPROVEN glue; RISC-V code runs on nanorun, x86-64 code natively through shim_x86):
#  1. examples + edge + edge_blt (the signed compare, Gen's `blt`: `cmp; jl`): translated code runs like B2's RISC-V code,
#     5 inputs each
#  2. translator fixpoint: jx86_x86 = jx86_rv(jx86_rv) reproduces itself
#  3. C with the translator back end (self_X): N_rv (B2-built) -> N_x86 -> N_x86 (fixpoint), = jx86(B2(self_X))
#  4. B2 translated (= N_x86 on C's source) compiles C's source to B2.bin exactly
#  5. J-level divu / remu through the D1 block (edge_j/divrem_x86.py: RISC-V = translated = Python model)
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); V=$D/..; W=${1:-$(mktemp -d)}; mkdir -p "$W"; W=$(cd "$W" && pwd)
[ "$(uname -m)" = x86_64 ] || { echo "test_jx86.sh: needs an x86-64 Linux host"; exit 77; }
cc -O2 "$V/run/nanorun.c" -o "$W/nanorun"; cc -O2 -Wall "$V/run/shim/shim_x86.c" -o "$W/shim_x86"
fail() { echo "FAIL: $*"; exit 1; }
NR() { "$W/nanorun" "$@" > /dev/null 2> "$W/nr.log" || true; }   # NR CODE IN OUT: RISC-V run (OUT written on success)
ST() { sed -n 's/^nanorun: //p' "$W/nr.log"; }                 # the last NR's status line (-12: out of work memory, Testing/notes/ALIAS_BUG.md)
X() { "$W/shim_x86" "$@" 2> /dev/null; }                    # X CODE < in > out: native x86-64 run
python3 "$D/build_jx86.py"
NR "$V/B2.bin" "$D/jx86_input.txt" "$W/jx86_rv.bin"; [ -s "$W/jx86_rv.bin" ] || fail "B2 rejects the translator ($(ST))"
NR "$V/B2.bin" "$D/self_X_input.txt" "$W/N_rv.bin"; [ -s "$W/N_rv.bin" ] || fail "B2 rejects self_X ($(ST))"
n=0
for f in "$V"/examples/*.lean "$V"/native_arm/edge/*.lean "$V"/native_arm/edge_blt/*.lean; do
  grep -v '^--' "$f" > "$W/p.src"; rm -f "$W/p.rv" "$W/p.x86"
  NR "$V/B2.bin" "$W/p.src" "$W/p.rv"; NR "$W/jx86_rv.bin" "$W/p.rv" "$W/p.x86"; [ -s "$W/p.x86" ] || fail "translator rejects $f ($(ST))"
  for x in "" "a" "hello world" "$(seq 1 300)" "$(printf '\377\376\001')"; do
    printf '%s' "$x" > "$W/in"; rm -f "$W/o1"
    s1=$("$W/nanorun" "$W/p.rv" "$W/in" "$W/o1" 2>&1 | sed -n 's/^nanorun: a0 = \(-*[0-9]*\).*/\1/p' || true); [ -f "$W/o1" ] || : > "$W/o1"
    s2=$("$W/shim_x86" "$W/p.x86" < "$W/in" 2>&1 > "$W/o2" | sed -n 's/^shim_x86: status \(-*[0-9]*\).*/\1/p' || true)
    [ "$s1" = "$s2" ] || fail "run $f [$x]: status $s1 (RISC-V) vs $s2 (x86-64)"
    { [ "$s1" != 0 ] && [ "$s1" != 1 ]; } || cmp -s "$W/o1" "$W/o2" || fail "run $f [$x]: output"
  done; n=$((n + 1))
done
echo "PASS examples + edge + edge_blt: $n programs x 5 inputs (RISC-V = translated x86-64, status and output)"
NR "$W/jx86_rv.bin" "$W/jx86_rv.bin" "$W/jx86_x86.bin"; X "$W/jx86_x86.bin" < "$W/jx86_rv.bin" | cmp -s - "$W/jx86_x86.bin" || fail "translator fixpoint"
echo "PASS translator fixpoint ($(wc -c < "$W/jx86_x86.bin") bytes)"
NR "$W/jx86_rv.bin" "$W/N_rv.bin" "$W/N_x86.bin"; X "$W/N_x86.bin" < "$D/self_X_input.txt" | cmp -s - "$W/N_x86.bin" || fail "self_X fixpoint"
echo "PASS self_X fixpoint: N_x86 compiles C+JX86 to itself ($(wc -c < "$W/N_x86.bin") bytes) = jx86(B2(self_X))"
X "$W/N_x86.bin" < "$V/self_S_input.txt" > "$W/B2_x.bin"; NR "$W/jx86_rv.bin" "$V/B2.bin" "$W/B2_x2.bin"; cmp -s "$W/B2_x.bin" "$W/B2_x2.bin" || fail "N_x86(C) != jx86(B2)"
X "$W/B2_x.bin" < "$V/self_S_input.txt" | cmp -s - "$V/B2.bin" || fail "translated B2 does not give B2.bin"
echo "PASS B2 as x86-64 (N_x86 on C's source, = jx86(B2)) compiles C's source to B2.bin exactly"
python3 -I "$D/edge_j/divrem_x86.py" "$W" "${ND:-200}" 1 || fail "divu / remu"
echo "test_jx86: all PASS"
