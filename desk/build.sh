#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh OUTDIR NANO: OUTDIR/desk.efi, the window manager: EFI/BOOT/BOOTX64.EFI on a FAT32 stick. NANO: a worktree at cdec48c6, as for nano/build.sh. Needs lean and x86_64-w64-mingw32-gcc (an assembler and a linker). UNPROVEN GLUE.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) N=$(cd "$2" && pwd) O=$(mkdir -p "$1/w" && cd "$1" && pwd) V=$(cd "$2" && pwd)/Testing/nano/v2self; W=$O/w
[ "$(git -C "$N" rev-parse HEAD)" = cdec48c6ded4c0fd603a08db4990624773d4cbe3 ]; git -C "$N" diff --quiet HEAD
[ -x "$W/nanorun" ] || cc -O2 "$V/run/nanorun.c" -o "$W/nanorun"
[ -s "$W/jx86.bin" ] || { python3 "$V/native_x86/build_jx86.py" > /dev/null; "$W/nanorun" "$V/B2.bin" "$V/native_x86/jx86_input.txt" "$W/jx86.bin" 1024 2> "$W/jx86.log"; }
for t in step paint desk; do s=$W/$t.lean
  cat "$H/nano/lib/tree.lean" "$H/nano/$t.lean" > "$s.new"; if [ -s "$W/$t.x86" ] && cmp -s "$s.new" "$s"; then rm "$s.new"; continue; fi
  mv "$s.new" "$s"; rm -f "$W/$t.rv" "$W/$t.x86"
  "$W/nanorun" "$V/B2.bin" "$s" "$W/$t.rv" 1024 2> "$W/$t.log" || true; [ -s "$W/$t.rv" ] || { echo "nano refuses $t: $(tail -1 "$W/$t.log")"; exit 1; }
  "$W/nanorun" "$W/jx86.bin" "$W/$t.rv" "$W/$t.x86" 1024 2> "$W/$t.xlog"; [ -s "$W/$t.x86" ]; echo "$t: $(stat -c %s "$W/$t.x86") bytes of code"; done
"$H/files.py" "$N" > "$O/files"; "$H/base.py" > "$O/base.lean"; mkdir -p "$O/gen"
lean --run "$O/base.lean" "$W" "$O/files" "$O/gen/prep" > "$O/gen/image"
x86_64-w64-mingw32-gcc -nostdlib -shared -Wl,--subsystem,10 -Wl,--no-insert-timestamp -Wl,--disable-auto-image-base -Wl,--disable-nxcompat -Wl,-e,efi_main -Wa,-I,"$O/gen" "$H/../start/entry.S" -o "$O/desk.efi"
python3 -c 'import sys; e, i = (open(f, "rb").read() for f in sys.argv[1:]); assert e.count(i) == 1' "$O/desk.efi" "$O/gen/image"; echo "$O/desk.efi: $(stat -c %s "$O/desk.efi") bytes, $(stat -c %s "$O/files") of them fonts and files"
