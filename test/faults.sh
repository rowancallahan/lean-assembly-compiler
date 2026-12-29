#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# faults.sh OUTDIR LEANDIR NANO: plants mistakes in copies of the programs of nano/; fuzz.py, listing.py, qemu.py must notice each. OUTDIR is what build.sh and fuzz.py made. UNPROVEN test glue.
set -euo pipefail
H=$(cd "$(dirname "$0")/.." && pwd); O=$(cd "$1" && pwd); L=$(cd "$2" && pwd); N=$(cd "$3" && pwd); export H O L N
one() { set -euo pipefail; f=$1 a=$2 b=$3; D=$(mktemp -d); trap 'rm -rf "$D"' EXIT; mkdir -p "$D/o/w"; cp -rL "$H/nano" "$H/start" "$H/test" "$D/"; cp -r "$O/w" "$O/spec" "$O/host" "$D/o/"; rm "$D/o/w/$f".*
  [ "$(grep -cF -- "$a" "$D/nano/$f.lean")" -ge 1 ] || { echo "BAD  $f: '$a' is not there"; exit 1; }
  python3 -c 'import sys; p, a, b = sys.argv[1:]; s = open(p).read(); open(p, "w").write(s.replace(a, b, 1))' "$D/nano/$f.lean" "$a" "$b"
  if [ $f = step ]; then "$D/nano/build.sh" "$D/o" "$N" > "$D/log" && ! "$D/test/fuzz.py" "$D/o" "$L" 120 7 > "$D/log" 2>&1; elif [ $f = dir ] || [ $f = list ] || [ "$b" = 'rd x i != 94' ]; then "$D/nano/build.sh" "$D/o" "$N" > "$D/log" && ! "$D/test/listing.py" "$D/o" 8000 7 > "$D/log" 2>&1; else "$D/start/build.sh" "$D/o" "$N" > "$D/log" && ! ONLY=$([ $f = path ] && echo medium || echo small) "$D/test/qemu.py" "$D/o" "$L" 1 1 "$N" > "$D/log" 2>&1; fi && grep -q "BAD\|STOP\|AssertionError" "$D/log" && echo "ok   noticed in $f: '$a' -> '$b'" || { echo "BAD  not noticed in $f: '$a' -> '$b'"; tail -3 "$D/log"; exit 1; }; }
export -f one
printf '%s\0' step 'p % 8 == 7' 'p % 8 == 6'  step 'if h ≤ n then' 'if h < n then'  step 'e - a < 200' 'e - a < 201'  step '900001 - y' '900000 - y' \
  step 'if b == 60 then (if s >>> 3 == 1 then (if s &&& 4 == 4' 'if b == 60 then (if s >>> 3 == 1 then (if 4 == 4'  step 'if z == 0 then' 'if z < 2 then'  step 'x p - 1) == 47' 'x p - 1) == 46'  step 't != 1 && t != 2 && rd x r' 't != 1 && rd x r'  step 'if k == 95 then e' 'if k == 94 then e'  dir 'dry n x b (k >>> 2) else 2' 'dry n x b (k >>> 2) else 0'  dir 'zer 16 x p == 1 then 2' 'zer 15 x p == 1 then 2'  dir '&&& 16 == 0 then 0 else di' '&&& 48 == 0 then 0 else di'  list '(b < 97 ||' '(b < 98 ||'  path 'rd x i != 92' 'rd x i != 94'  list 'rd x p == 0xE5' 'rd x p == 0xE4'  list '&&& 8 == 0' '&&& 9 == 0'  list 'b != 46' 'b != 45'  list '(s &&& 1) * 128' '(s &&& 1) * 64' \
  list 'rd x (p + 13) == k' 'rd x (p + 13) != k'  list 'go n x (p + 32) 1 (rd x (p + 13)) (u + h) o' 'go n x (p + 32) 1 (rd x (p + 13)) u o'  list 'go n x (p + 32) 0 0 (u + h) (ent x p 0 o)' 'go n x (p + 32) 0 0 u (ent x p 0 o)'  dir 'k >>> 2 < 0x0FFFFFF8' 'k >>> 2 < 0x0FFFFFFF'  \
  path 'if rd x 0 == 1 then 1 else 0' 'if rd x 0 != 0 then 1 else 0'  pixels 'k == 5 && p < 5' 'k == 5 && p < 4' | xargs -0 -n 3 -P 3 bash -c 'one "$@"' _
