#!/bin/sh
# Builds the compiled Lean page painter as ./paintpage.  LEAN=path/to/lean.
set -eu
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
LEANC=$(dirname "$(command -v "$LEAN")")/leanc
out=$(mktemp -d)
for m in Paint Quick Curve Cache Page; do
  LEAN_PATH="$out" $LEAN -o "$out/$m.olean" -c "$out/$m.c" $m.lean
done
$LEANC -O3 "$out/Paint.c" "$out/Quick.c" "$out/Curve.c" "$out/Cache.c" "$out/Page.c" -o paintpage
rm -rf "$out"
