#!/bin/sh
# Compiles the Lean painter (which checks the proofs), lists the axioms, and
# compares it and the C rasterizer on random polygons.  LEAN=path/to/lean.
set -eu
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
out=$(mktemp -d)
for m in Paint Area Quick Curve Proof PageProof Cache CacheProof; do
  LEAN_PATH="$out" $LEAN -o "$out/$m.olean" $m.lean
done
printf 'import CacheProof\n#print axioms Paint.pictureFast_eq\n#print axioms Paint.Quick.render_eq\n#print axioms Paint.Quick.paintAll_eq\n#print axioms Paint.Quick.picture_shift\n#print axioms Paint.Quick.paintUses_eq\n#print axioms Paint.Quick.drawUses_get\n' > "$out/Ax.lean"
LEAN_PATH="$out" $LEAN "$out/Ax.lean"
LEAN_PATH="$out" $LEAN --run Test.lean > "$out/shapes.txt"
cc -O2 -Wall -Wextra check_c.c ../src/raster.c -o "$out/check_c" -lm
"$out/check_c" < "$out/shapes.txt"
rm -rf "$out"
