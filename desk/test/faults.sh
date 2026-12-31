#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# faults.sh OUT CHK NANO: planted mistakes in the programs must be noticed by fuzz.py. The Lean text that `paint` and `desk` are compared with stays the right one. UNPROVEN test glue.
set -euo pipefail
export H=$(cd "$(dirname "$0")" && pwd) O=$(cd "$1" && pwd) C=$(cd "$2" && pwd) N=$(cd "$3" && pwd)
one() { set -euo pipefail; IFS='|' read -r t a b <<< "$1"; d=$(mktemp -d "$O/fault.XXXX"); mkdir "$d/w"; V=$N/Testing/nano/v2self; cp "$O"/w/*.x86 "$d/w/"
  cat "$H/../nano/lib/tree.lean" "$H/../nano/$t.lean" | A="$a" B="$b" python3 -c 'import os, sys; t = sys.stdin.read(); a = os.environ["A"]; assert t.count(a) == 1, (t.count(a), a); sys.stdout.write(t.replace(a, os.environ["B"]))' > "$d/w/$t.lean"
  "$O/w/nanorun" "$V/B2.bin" "$d/w/$t.lean" "$d/w/$t.rv" 1024 2> /dev/null; [ -s "$d/w/$t.rv" ] || { echo "BAD  nano refuses $1"; exit 1; }; "$O/w/nanorun" "$O/w/jx86.bin" "$d/w/$t.rv" "$d/w/$t.x86" 1024 2> /dev/null
  if "$H/fuzz.py" "$d" "$C" "$N" 100 7 > "$d/log" 2>&1; then echo "BAD  not noticed: $1"; exit 1; fi; grep -q "AssertionError: BAD $t" "$d/log" || { echo "BAD  another reason: $1"; tail -3 "$d/log" | cut -c1-300; exit 1; }; rm -r "$d"; echo "ok   noticed: $1"; }
export -f one
xargs -P 4 -d '\n' -I{} bash -c 'one "$1"' _ {} <<'L'
step|80 ≤ (if k == 22|79 ≤ (if k == 22
step|if c < 16 &&|if c < 17 &&
step|if f + 1 < c then f else f - 1|if f + 2 < c then f else f - 1
step|if q == t then cpy 124 x (p + 4) q o|if q == t then cpy 124 x (p + 8) q o
step|else swap x 0 (spot 31 x 160 0) t e|else swap x 0 t (spot 31 x 160 0) e
step|k == 106 && s + 2 < l4 x 520|k == 106 && s + 1 < l4 x 520
step|if t < 20 then s - t|if t < 19 then s - t
step|s < 57344|s < 61440
paint|if a + e / w < b &&|if a + e / w + 1 < b &&
paint|row n x t q (w - w / 2) h y|row n x t q (w / 2) h y
paint|if y < h / 2 then row|if y ≤ h / 2 then row
paint|if q < b then ink x 528|if q ≤ b then ink x 528
paint|b == 32 && z ≤ q|b == 32 && z < q
paint|if j == 7 - p % 8 then 318|if j == 6 - p % 8 then 318
paint|if n < 10 then 48 + n else 87 + n|if n < 10 then 48 + n else 55 + n
paint|if t == f then t + 1 else t|t
paint|rd x 132 < 24|rd x 132 < 25
paint|rd x 130 ≤ 12|rd x 130 ≤ 13
paint|if g * (y / g + 1) ≤ h && i < l4 x d|if i < l4 x d
paint|if 0 < c && a < e then c|if 0 < c then c
paint|(tim x j) ((i - c) % w / 2)|(tim x j) ((i - c) % w)
paint|5 + 3 * b * ((y - t) / s)) b s|5 + 3 * c * ((y - t) / s)) b s
paint|(mid x (b * s) w) 0 v o|(mid x b w) 0 v o
paint|h < c * s && h < y + 3|h < c * s && h < y + 2
paint|w < b * s && 2 ≤ w|w < b && 2 ≤ w
paint|let j := y / g + (if s < c then 0 else s + 1 - c) + 1|let j := y / g + (if s < c then 0 else s - c) + 1
desk|(y + h / 2) (h - h / 2)|(y + h / 2) (h / 2)
desk|l4 x 8 != 160|l4 x 8 != 159
desk|rd x 529 + 4;|rd x 529 + 5;
L
