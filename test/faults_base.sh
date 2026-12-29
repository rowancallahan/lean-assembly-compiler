#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# faults_base.sh OUTDIR LEANDIR NANO: plants mistakes in copies of start/base.lean, which the tests under Linux must notice, and of start/entry.S, which dirty.py and gate.py must notice in QEMU; so must they for `qemu:base.lean`, where the base asks the firmware for something else: it calls WriteBlocks once, or an address that stood in a sector. OUTDIR as for test/gate.py. UNPROVEN test glue.
# (The proof of base.lean says its pieces word for word, so it breaks at any change, also at a harmless one: that would show nothing.)
set -euo pipefail
H=$(cd "$(dirname "$0")/.." && pwd); O=$(cd "$1" && pwd); L=$(cd "$2" && pwd); N=$(cd "$3" && pwd); export H O L N
one() { set -euo pipefail; f=${1#qemu:} q=$1 a=$2 b=$3; D=$(mktemp -d); trap 'rm -rf "$D"' EXIT; mkdir -p "$D/o"; cp -rL "$H/nano" "$H/start" "$H/test" "$D/"; cp -r "$O"/{w,spec,host,dot,small.font,small.img} "$D/o/"
  python3 -c 'import sys; p, a, b = sys.argv[1:]; s = open(p).read(); assert s.count(a) == 1, (a, s.count(a)); open(p, "w").write(s.replace(a, b))' "$D/start/$f" "$a" "$b"
  if [ $q = base.lean ]; then lean --run "$D/start/base.lean" "$D/o/w" "$D/o/dot" > "$D/image"; mv "$D/image" "$D/o/w/image"; bad() { "$D/test/fuzz.py" "$D/o" "$L" 60 7 && "$D/test/listing.py" "$D/o" 300 7 && "$D/test/slow.py" "$D/o"; }
  else MAIN=entry.S "$D/start/build.sh" "$D/o" "$N" > "$D/log" 2>&1 || { tail -3 "$D/log"; echo "BAD  $f: '$b' is not built"; exit 1; }; mcopy -o -i "$D/o/small.img" "$D/o/small.efi" ::/EFI/BOOT/BOOTX64.EFI; bad() { timeout -s INT 200 "$D/test/dirty.py" "$D/o" "$N" && timeout -s INT 900 "$D/test/gate.py" "$D/o" "$N"; }; fi
  ! bad > "$D/log" 2>&1 || { echo "BAD  $f: '$b' was not noticed"; exit 1; }; echo "ok   $f: '$b' noticed: $(tail -1 "$D/log" | cut -c1-120)"; }
export -f one
printf '%s\0' base.lean '.ld 0 3 0, .lea 0 0 1, .st 3 0 0' '.ld 0 3 0, .lea 0 0 0, .st 3 0 0'  base.lean '.shl 1 32, .shr 1 48' '.shl 1 48, .shr 1 48'  base.lean '.lab 112, .shl 2 32, .or 0 2' '.lab 112, .shl 2 32'  base.lean '.num 0 1, .st 3 0 0, .num 0 0, .st 3 8 0' '.num 0 0, .st 3 0 0, .num 0 0, .st 3 8 0' \
  base.lean '.lab 213, .jr 10' '.lab 213, .jmp loop'  base.lean '.lab 208, .num 12 BUF' '.lab 208, .num 12 (BUF + 1)'  base.lean '.ld 0 11 192, .ld 1 11 120, .add 0 1' '.ld 0 11 192, .ld 1 11 200, .add 0 1' \
  qemu:base.lean "  real 1 GRAPHICS, real 8" "  [.num 3 DEV, .ld 2 3 0], peek 220 (V + 0x2200) 40, [.num 3 DEV, .ld 1 3 0, .ld 2 3 8, .num 8 0, .num 9 512], real 10 BUF, [.ld 0 11 0x2220], gate 221, real 1 GRAPHICS, real 8"  qemu:base.lean 'real 10 BUF, [.ld 0 3 16]' 'real 10 BUF, [.num 3 BUF, .ld 0 3 0]' \
  entry.S 'mov [rsp + 32], r10' 'nop'  entry.S $'begin:\n  cli' 'begin:'  entry.S 'mov ecx, 0x4000000 / 8' 'mov ecx, 0x3000000 / 8'  entry.S $'  mov cr3, rbx\n  mov r15' '  mov r15'  entry.S $'  mov cr3, rbx\n  mov rsp' '  mov rsp'  entry.S 'mov [rip + from], r15' 'mov [rip + from], r14' | xargs -0 -n 3 -P ${JOBS:-2} bash -c 'one "$@"' _
