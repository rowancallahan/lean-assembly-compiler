#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh OUTDIR NANO [FONT]: from MAIN, boot.c, efi.c or entry.S, OUTDIR/FONT.efi (small, medium, large; default all three): copy one of them to EFI/BOOT/BOOTX64.EFI on a disk with a FAT32 file system. Needs x86_64-w64-mingw32-gcc. UNPROVEN GLUE.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); N=$(cd "$2" && pwd); "$H/../nano/build.sh" "$1" "$N"; O=$(cd "$1" && pwd)
for s in ${3:-small medium large}; do mkdir -p "$O/gen/$s"
  python3 - "$N/Testing/programs/drivers/fonts/$s.pgm" "$O/$s.font" <<'P'
import sys
magic, wh, top, b = open(sys.argv[1], "rb").read().split(b"\n", 3); w, h = map(int, wh.split()); assert (magic, top, w % 95, len(b)) == (b"P5", b"255", 0, w * h); c = w // 95
open(sys.argv[2], "wb").write(bytes([c, h]) + b"".join(b[y * w + i * c:y * w + i * c + c] for i in range(95) for y in range(h)))
P
  if [ "${MAIN:-boot.c}" = entry.S ]; then      # no C: the entry, and the image from Lean as it is
    lean --run "$H/base.lean" "$O/w" "$O/$s.font" > "$O/gen/$s/image"; x86_64-w64-mingw32-gcc -nostdlib -shared -Wl,--subsystem,10 -Wl,--no-insert-timestamp -Wl,--disable-auto-image-base -Wl,-e,efi_main -Wa,-I,"$O/gen/$s" "$H/entry.S" -o "$O/$s.efi"
    python3 -c 'import sys; e, i = (open(f, "rb").read() for f in sys.argv[1:]); assert e.count(i) == 1' "$O/$s.efi" "$O/gen/$s/image"; echo "$O/$s.efi: $(stat -c %s "$O/$s.efi") bytes, with the image once in it"; continue; fi
  { t=; for n in step cat echo grep head sort wc tail fat pixels dir path list once tree drive swap; do echo "__asm__(\".section .rdata,\\\"dr\\\"\\nb_$n: .incbin \\\"$O/w/$n.x86\\\"\\ne_$n: .byte 0\\n.text\\n\"); extern const u8 b_$n[], e_$n[];"; t+="{b_$n, e_$n}, "; done
    echo "static const struct { const u8 *code, *end; } programs[] = {$t};"; echo "__asm__(\".section .rdata,\\\"dr\\\"\\nfont: .incbin \\\"$O/$s.font\\\"\\n.text\\n\"); extern const u8 font[];"; } > "$O/gen/$s/programs.h"
  x86_64-w64-mingw32-gcc -O2 -Wall -Werror -Wno-parentheses -ffreestanding -fno-stack-protector -mno-red-zone -mgeneral-regs-only -nostdlib -shared -Wl,--subsystem,10 -Wl,--no-insert-timestamp -Wl,--disable-auto-image-base -Wl,-e,efi_main -I "$O/gen/$s" "$H/${MAIN:-boot.c}" -o "$O/$s.efi"
  echo "$O/$s.efi: $(stat -c %s "$O/$s.efi") bytes"; done
