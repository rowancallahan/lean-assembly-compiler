#!/usr/bin/env bash
# build.sh OUTDIR: nano compiles the tools (../cli/build.sh), then OUTDIR/disk/EFI/BOOT/BOOTX64.EFI: copy the folder disk to a USB stick with a FAT file system, or run test.py. UNPROVEN GLUE.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); O=$(mkdir -p "$1" && cd "$1" && pwd); C=$H/../cli; "$C/build.sh" "$O/tools" > "$O/tools.log"; g="$O/gen"; mkdir -p "$g" "$O/disk/EFI/BOOT"
{ echo "typedef struct { const char *name; const u8 *code, *end; int in, files, status, empty, count, names; } Tool;"; tab=""
for s in "$C"/tools/*.lean; do t=$(basename "$s" .lean); h() { sed -n "s/^-- $1: //p" "$s" | grep . || echo "$2"; }
  echo "__asm__(\".section .rdata\\nblob_$t: .incbin \\\"$O/tools/w/$t.x86\\\"\\nend_$t: .byte 0\\n.text\\n\"); extern const u8 blob_$t[], end_$t[];"
  tab+="{\"$t\", blob_$t, end_$t, $([ "$(h stdin no)" = yes ] && echo 1 || echo 0), $(h files 0 | sed s/all/-1/), $([ "$(h status no)" = first ] && echo 1 || echo 0), $(h empty 0), $([ "$(h args no)" = count ] && echo 1 || echo 0), $([ "$(h names no)" = yes ] && echo 1 || echo 0)}, "
done
"$O/tools/w/nanorun" "$O/tools/w/jx86.bin" "$C/../../nano/v2self/B2.bin" "$O/tools/w/nano.x86" 1024 2> /dev/null; "$O/tools/w/nanorun" "$O/tools/w/jx86.bin" "$O/tools/w/jx86.bin" "$O/tools/w/tox86.x86" 1024 2> /dev/null
for t in nano tox86; do
  echo "__asm__(\".section .rdata\\nblob_$t: .incbin \\\"$O/tools/w/$t.x86\\\"\\nend_$t: .byte 0\\n.text\\n\"); extern const u8 blob_$t[], end_$t[];"; tab+="{\"$t\", blob_$t, end_$t, 1, 0, 0, 0, 0, 0}, "
done; echo "static const Tool tools[] = {$tab{0}};"; } > "$g/tools.h"
x86_64-w64-mingw32-gcc -O2 -Wall -Wno-parentheses -Wno-unused -ffreestanding -fno-stack-protector -mno-red-zone -mgeneral-regs-only -nostdlib -shared -Wl,--subsystem,10 -Wl,-e,efi_main -I "$g" "$H/boot.c" -o "$O/disk/EFI/BOOT/BOOTX64.EFI"
echo "$(stat -c %s "$O/disk/EFI/BOOT/BOOTX64.EFI") bytes: $O/disk/EFI/BOOT/BOOTX64.EFI"
