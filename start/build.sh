#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh OUTDIR NANO [FONT]: from entry.S and base.lean OUTDIR/FONT.efi (small, medium, large; default all three): copy one of them to EFI/BOOT/BOOTX64.EFI on a disk with a FAT32 file system. Needs lean and x86_64-w64-mingw32-gcc, here only an assembler and a linker. UNPROVEN GLUE.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); N=$(cd "$2" && pwd); "$H/../nano/build.sh" "$1" "$N"; O=$(cd "$1" && pwd)
for s in ${3:-small medium large}; do mkdir -p "$O/gen/$s"
  python3 - "$N/Testing/programs/drivers/fonts/$s.pgm" "$O/$s.font" <<'P'
import sys
magic, wh, top, b = open(sys.argv[1], "rb").read().split(b"\n", 3); w, h = map(int, wh.split()); assert (magic, top, w % 95, len(b)) == (b"P5", b"255", 0, w * h); c = w // 95
open(sys.argv[2], "wb").write(bytes([c, h]) + b"".join(b[y * w + i * c:y * w + i * c + c] for i in range(95) for y in range(h)))
P
  lean --run "$H/base.lean" "$O/w" "$O/$s.font" "$O/gen/$s/prep" > "$O/gen/$s/image"      # the base and the programs, from Lean as they are
  x86_64-w64-mingw32-gcc -nostdlib -shared -Wl,--subsystem,10 -Wl,--no-insert-timestamp -Wl,--disable-auto-image-base -Wl,--disable-nxcompat -Wl,-e,efi_main -Wa,-I,"$O/gen/$s" "$H/entry.S" -o "$O/$s.efi"
  python3 -c 'import sys; e, i = (open(f, "rb").read() for f in sys.argv[1:]); assert e.count(i) == 1' "$O/$s.efi" "$O/gen/$s/image"; echo "$O/$s.efi: $(stat -c %s "$O/$s.efi") bytes, with the image once in it"; done
