#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh OUTDIR NANO: nano compiles nano/*.lean here, and from its own commit the tools and `fat`, into x86-64 code OUTDIR/w/NAME.x86. UNPROVEN GLUE around the compiler.
set -euo pipefail
export H=$(cd "$(dirname "$0")" && pwd) N=$(cd "$2" && pwd) O=$(mkdir -p "$1/w" && cd "$1/w" && pwd); export V=$N/Testing/nano/v2self C=$N/Testing/programs/cli
c=$(git -C "$N" rev-parse HEAD); # The base keeps 3 MiB for the output of drive (REC) and 30 MiB for the others, and does not look how long one is: it rests on lists that end at 2^21 numbers, as they do in this nano. With one whose lists grow, first prove a bound for each output, then change this line.
[ "$c" = cdec48c6ded4c0fd603a08db4990624773d4cbe3 ] || { echo "nano/build.sh: another nano; how long can its lists get?" >&2; exit 1; }
git -C "$N" diff --quiet HEAD; [ "$(cat "$O/nano" 2> /dev/null)" = "$c" ] || { rm -f "$O"/*.{rv,x86,bin} "$O/nanorun"; echo "$c" > "$O/nano"; }      # another compiler: everything anew
[ -x "$O/nanorun" ] || cc -O2 "$V/run/nanorun.c" -o "$O/nanorun"
[ -s "$O/jx86.bin" ] || { python3 "$V/native_x86/build_jx86.py" > /dev/null; "$O/nanorun" "$V/B2.bin" "$V/native_x86/jx86_input.txt" "$O/jx86.bin" 1024 2> "$O/jx86.log"; }
one() { set -euo pipefail; f=$1; t=$(basename "$f" .lean); s=$O/$t.lean
  { for l in $(sed -n 's/^-- lib: //p' "$f"); do cat "$C/lib/$l.lean"; done; [ $t != dir ] || sed "/^def m /,\$d" "$N/Testing/programs/drivers/nano/fat.lean"; cat "$f"; } > "$s.new"
  [ -s "$O/$t.x86" ] && cmp -s "$s.new" "$s" && { rm "$s.new"; exit 0; }
  mv "$s.new" "$s"; rm -f "$O/$t.rv" "$O/$t.x86"
  "$O/nanorun" "$V/B2.bin" "$s" "$O/$t.rv" 1024 2> "$O/$t.log" || true; [ -s "$O/$t.rv" ] || { echo "nano refuses $t: $(tail -1 "$O/$t.log")"; exit 1; }
  "$O/nanorun" "$O/jx86.bin" "$O/$t.rv" "$O/$t.x86" 1024 2> "$O/$t.xlog"; [ -s "$O/$t.x86" ]; echo "$t: $(stat -c %s "$O/$t.x86") bytes of code"; }
export -f one
printf '%s\n' "$H"/*.lean $(sed -n 's/^TOOLS="\(.*\)"/\1/p' "$H/../spec/tools.sh" | tr " " "\n" | sed "s|.*|$C/tools/&.lean|") "$N/Testing/programs/drivers/nano/fat.lean" | xargs -P 4 -I{} bash -c 'one {}'
