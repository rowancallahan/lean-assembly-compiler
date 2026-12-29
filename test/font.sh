#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# font.sh OUTDIR LEANDIR: the bytes of the three fonts that build.sh put into the .efi files are the ones of the theorem (fontBytes, proofs/Drawn.lean). LEANDIR: what check.sh made.
set -euo pipefail
O=$(cd "$1" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$2"
cat > "$T/F.lean" <<'L'
import Drawn
deriving instance Inhabited for Screen
def main (a : List String) : IO Unit := do
  let s := match a with | ["small"] => small 80 25 | ["medium"] => medium 80 25 | ["large"] => large 80 25 | _ => panic! "which font?"
  (← IO.getStdout).write ⟨(s.w.toUInt8 :: s.h.toUInt8 :: Step.fontBytes s).toArray⟩
L
for f in small medium large; do LEAN_PATH=. lean --run "$T/F.lean" $f > "$T/$f" || { cat "$T/$f"; exit 1; }; cmp "$T/$f" "$O/$f.font"; echo "ok   $f: $(stat -c %s "$T/$f") bytes"; done
