#!/bin/bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh: makes build/ipc.elf and build/spin.elf from Lean's C output. Needs `lake build` before, and
# riscv64-linux-gnu-gcc. The few functions of Lean's own library that are used are compiled from the toolchain's source.
set -euo pipefail
cd "$(dirname "$0")/.."
T=$(lean --print-prefix)
mkdir -p build
rm -f build/*.o build/ipc.elf build/spin.elf   # so that a compile that fails in the background is seen at the link
CC="riscv64-linux-gnu-gcc -O2 -DNDEBUG -march=rv64gc -mabi=lp64d -mcmodel=medany -ffreestanding -fno-pic -fno-stack-protector
  -ffunction-sections -fdata-sections -fno-builtin -Iqemu/include -I$T/include"
for m in Init/Prelude Init/Data/List/Basic Init/Data/List/Impl Init/GetElem Init/Data/Option/Basic; do
  o=build/$(echo $m | tr / _); [ -e $o.c ] || lean -R $T/src/lean -c $o.c $T/src/lean/$m.lean & done
wait
objs=
cc() { $CC -w -c $1 -o $2 & objs="$objs $2"; }
for f in $(cd .lake/build/ir && find SEL4 -name '*.c') ; do cc .lake/build/ir/$f build/$(echo ${f%.c} | tr / _).o; done
for m in build/Init_*.c; do cc $m ${m%.c}.o; done
for f in rt big start.S; do case $f in *.S) cc qemu/$f build/start.o;; *) cc qemu/$f.c build/$f.o;; esac; done
i=0
for p in ipc spin; do
  .lake/build/bin/simtest asm $p > build/user_$p.S
  $CC -c build/user_$p.S -o build/user_$p.o &
  $CC -Wall -Wno-unused -DSYSTEM=$i -c qemu/glue.c -o build/glue_$p.o &
  i=1
done
wait
for p in ipc spin; do
  # the constants of Lean's library that need an initialiser are not used (gc-sections drops them), so those are empty
  $CC -static -nostdlib -Wl,--gc-sections -Wl,--build-id=none -T qemu/link.ld -o build/$p.elf $objs build/user_$p.o build/glue_$p.o \
    $(riscv64-linux-gnu-nm -u build/SEL4_*.o | grep -oE 'initialize_(Init|Std)\w*' | sort -u | sed 's/.*/-Wl,--defsym=&=init_nothing/') -lgcc
done
