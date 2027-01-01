#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
# build.sh SRCDIR OUT.elf DECIDE.a64 PROGRAM.S[@TICKS]... : the system of SRCDIR with these programs, in this
# order. TICKS: the program's time limit in ticks of the counter (without it: one second).
set -euo pipefail
S=$(cd "$1" && pwd); OUT=$2; DEC=$(realpath "$3"); shift 3
H=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
CC="aarch64-linux-gnu-gcc -nostdlib -static -fno-pic -no-pie -Wl,--build-id=none"
{ printf '    .section .rodata\n    .balign 8\n    .globl progs, nprogs\nnprogs: .quad %d\nprogs:\n' $#
  i=0; for p in "$@"; do t=0; case $p in *@*) t=${p##*@};; esac
    printf '    .quad p%d, p%d_end - p%d, %d\n' $i $i $i "$t"; i=$((i+1)); done
  i=0; for p in "$@"; do p=${p%@*}
    $CC -I"$H" -Wl,--no-warn-rwx-segments,-Ttext=0x80400000,-Tbss=0x80401000 "$p" -o "$W/p$i.elf"
    aarch64-linux-gnu-objcopy -O binary -j .text "$W/p$i.elf" "$W/p$i.bin"
    test "$(stat -c %s "$W/p$i.bin")" -le 4096
    printf 'p%d: .incbin "%s"\np%d_end:\n' $i "$W/p$i.bin" $i; i=$((i+1)); done
} > "$W/progs.S"
$CC -I"$S" -DDECIDE="\"$DEC\"" -Wl,-T,"$S/link.ld" "$S/kernel.S" "$S/adapter.S" "$S/drivers.S" "$W/progs.S" -o "$OUT"
