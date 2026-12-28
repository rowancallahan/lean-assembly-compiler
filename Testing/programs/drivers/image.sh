#!/usr/bin/env bash
# image.sh OUTDIR [NANODIR]: ../uefi/build.sh for the tools, build.sh for the programs in nano/, (kept if it is there), then OUTDIR/disk/EFI/BOOT/BOOTX64.EFI from drivers.c. Needs x86_64-w64-mingw32-gcc. UNPROVEN GLUE.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); O=$(mkdir -p "$1/gen" && cd "$1" && pwd)
{ [ -s "$O/box/disk/EFI/BOOT/BOOTX64.EFI" ] || "$H/../uefi/build.sh" "$O/box" > "$O/box.log" 2>&1; } & "$H/build.sh" "$O" "${2:-$H/nano}"; wait $! || { tail -20 "$O/box.log"; exit 1; }
for f in "$O"/w/*.x86 "$O/font.bin"; do n=$(basename "$f"); n=${n%.*}; [ $n = jx86 ] || echo "__asm__(\".section .rdata\\nblob_$n: .incbin \\\"$f\\\"\\nend_$n: .byte 0\\n.text\\n\"); extern const u8 blob_$n[], end_$n[];"; done > "$O/gen/drv.h"
mkdir -p "$O/disk/EFI/BOOT"
cc() { x86_64-w64-mingw32-gcc -O2 -Wall -Wno-parentheses -Wno-unused -ffreestanding -fno-stack-protector -mno-red-zone -mgeneral-regs-only -nostdlib -shared -Wl,--subsystem,10 -Wl,-e,efi_main \
  -I "$O/gen" -I "$O/box/gen" "$H/drivers.c" "$@" 2> "$O/cc.log" || { cat "$O/cc.log"; exit 1; }; ! grep -A5 'warning:' "$O/cc.log"; }
cc -o "$O/disk/EFI/BOOT/BOOTX64.EFI"; mkdir -p "$O/slow/EFI/BOOT"; cc -DCODES=32 -DSLOW=5000000 -o "$O/slow/EFI/BOOT/BOOTX64.EFI"      # the second one is for test.py
echo "$(stat -c %s "$O/disk/EFI/BOOT/BOOTX64.EFI") bytes: $O/disk/EFI/BOOT/BOOTX64.EFI"
