#!/bin/sh
# Compiles the Lean painter (which checks the proofs), lists the axioms, and
# compares it and the C rasterizer on random polygons.  LEAN=path/to/lean.
set -eu
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
out=$(mktemp -d)
$LEAN -o "$out/Paint.olean" Paint.lean
LEAN_PATH="$out" $LEAN -o "$out/Area.olean" Area.lean
printf 'import Paint\n#print axioms Paint.pictureFast_eq\n' > "$out/Ax.lean"
LEAN_PATH="$out" $LEAN "$out/Ax.lean"
LEAN_PATH="$out" $LEAN --run Test.lean > "$out/shapes.txt"
cc -O2 -Wall -Wextra check_c.c ../src/raster.c -o "$out/check_c" -lm
"$out/check_c" < "$out/shapes.txt"
rm -rf "$out"
