#!/usr/bin/env bash
# why.sh OUT PROGRAM: `accepted` if nano (OUT/B2.x86) gives code for PROGRAM; else what `why` says (both built in OUT by test.py).  `why` has no code generator: if it finds nothing, the code is too long.
# If it ran out of work memory (status -12), as the compiler does then too, that.  UNPROVEN glue.
set -euo pipefail
E=$(mktemp); trap 'rm -f "$E"' EXIT
L=$(($(wc -c < "$2") + 1))   # the longest input of these two runs: a text over 1 MiB is for the compiler to refuse
if [ "$("$1/sx" "$1/B2.x86" "$L" < "$2" 2> /dev/null | head -c 1 | wc -c)" = 1 ]; then echo accepted; exit 0; fi
r=0; w=$(env -u NANO_ACCEPTED "$1/sx" "$1/why.x86" "$L" < "$2" 2> "$E") || r=$?
if [ $r = 0 ]; then
  if [ "$w" = accepted ]; then echo 'the code of this program is longer than 262,143 instructions, the most that nano writes: it must be divided'; else echo "$w"; echo "(nano reads a program as Lean $(sed 's/.*:v//' "$(dirname "$0")/../../../lean-toolchain") does)"; fi
  exit 0
fi
grep -q '^shim_x86: status -12, ' "$E" || { cat "$E" >&2; exit "$r"; }
echo 'nano ran out of work memory, before it knew whether the program is right: the program is too large for it'
exit 1
