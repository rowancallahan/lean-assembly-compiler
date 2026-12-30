#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh OUTDIR NANO: nano compiles files/nano/*.lean into x86-64 code OUTDIR/f/NAME.x86; OUTDIR/f/host runs one of them on disk images (test/files_host.c). Apart from nano/build.sh, so that nothing of the trusted screen changes. UNPROVEN GLUE.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); N=$(cd "$2" && pwd); O=$(mkdir -p "$1/f" && cd "$1/f" && pwd); V=$N/Testing/nano/v2self
[ "$(git -C "$N" rev-parse HEAD)" = cdec48c6ded4c0fd603a08db4990624773d4cbe3 ] && git -C "$N" diff --quiet HEAD || { echo "nano is not at its fixed commit" >&2; exit 1; }
[ -x "$O/nanorun" ] || cc -O2 "$V/run/nanorun.c" -o "$O/nanorun"
[ -s "$O/jx86.bin" ] || { python3 "$V/native_x86/build_jx86.py" > /dev/null; "$O/nanorun" "$V/B2.bin" "$V/native_x86/jx86_input.txt" "$O/jx86.bin" 1024 2> "$O/jx86.log"; }
t=change; s=$O/$t.lean; "$H/text.sh" > "$s.new"
if cmp -s "$s.new" "$s" && [ -s "$O/$t.x86" ]; then rm "$s.new"; else
  mv "$s.new" "$s"; : > "$O/$t.rv"; : > "$O/$t.x86"
  "$O/nanorun" "$V/B2.bin" "$s" "$O/$t.rv" 1024 2> "$O/$t.log" || true; [ -s "$O/$t.rv" ] || { echo "nano refuses $t: $(tail -1 "$O/$t.log")"; exit 1; }
  "$O/nanorun" "$O/jx86.bin" "$O/$t.rv" "$O/$t.x86" 1024 2> "$O/$t.xlog"; [ -s "$O/$t.x86" ]; echo "$t: $(stat -c %s "$O/$t.x86") bytes of code"; fi
cc -O2 -Wall "$H/../../test/files_host.c" -o "$O/host"
