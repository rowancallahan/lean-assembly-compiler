#!/usr/bin/env bash
# M1 native check (Testing/notes/X86_PLAN.md §4/§6): the bytes of the PROVED program X86K.m1 (Testing/x86/X86K/M1Prog.lean)
# run natively through shim_x86 (Testing/nano/v2self/run/shim/shim_x86.c) and must copy their input to their output.
# Needs the x86 build (Main/lakefile-x86.toml) and an x86-64 Linux host. Not trusted; a test.
set -euo pipefail
R=$(cd "$(dirname "$0")/../../.." && pwd); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
export PATH=$HOME/.elan/bin:$PATH
cc -O2 -Wall "$R/Testing/nano/v2self/run/shim/shim_x86.c" -o "$W/shim_x86"
( cd "$R/Main" && lake -f lakefile-x86.toml --packages=lake-packages-x86.json build X86K.M1Prog >/dev/null &&
  X86_OUT="$W/m1.bin" lake -f lakefile-x86.toml --packages=lake-packages-x86.json env lean ../Testing/x86/check/M1Bytes.lean )
[ "$(wc -c < "$W/m1.bin")" = 68 ]
n=0
for len in 0 1 7 4096 100000 1048576; do
  head -c $len /dev/urandom > "$W/in"
  "$W/shim_x86" "$W/m1.bin" < "$W/in" > "$W/out" 2>/dev/null
  cmp -s "$W/in" "$W/out"; n=$((n + 1))
done
echo "m1_native: $n inputs (0 B to 1 MiB) copied exactly by the proved program, natively"
