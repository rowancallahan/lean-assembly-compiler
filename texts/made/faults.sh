#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# faults.sh WORK TEXT CODE NANO MEMBOUND: run.sh (RUN=tree.sh: tree.sh) must fail, at the comparison with the file, (1) with one byte of the code changed, (2) with one character of the text `words.lean` changed, so that the compiler gives other code. Only for words.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) O=$(mkdir -p "$1" && cd "$1" && pwd)
F=files; [ "${RUN:-run.sh}" = run.sh ] || F=TreeFiles
python3 -I -c 'import sys; c, t, o = sys.argv[1:]; b = bytearray(open(c, "rb").read()); b[100] ^= 1; open(o + "/byte.x86", "wb").write(b); s = open(t).read(); a = "x i == 32 "; assert s.count(a) == 1; open(o + "/words.lean", "w").write(s.replace(a, "x i == 33 "))' "$3" "$2" "$O"
for f in "byte $2 $O/byte.x86" "text $O/words.lean $3"; do read -r n t c <<< "$f"
  ! bash "$H/${RUN:-run.sh}" "$O/$n" "$t" "$c" "$4" "$5" > "$O/$n.out" 2>&1 || { echo "NOT NOTICED  $n"; exit 1; }
  grep -qx "BAD  $F" "$O/$n.out" && grep -q "$F.lean.*error: (kernel)" "$O/$n/$F.log" || { tail -20 "$O/$n.out"; echo "BAD  $n: failed, but not where it should"; exit 1; }
  echo "ok   changed $n is noticed"
done
