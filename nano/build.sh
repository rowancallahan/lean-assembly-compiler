#!/bin/bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh: nano compiles the text of Bytes/Lookup.lean after the line `-- nano`; build/lookup.elf runs it on the cases.
# nano itself is cloned outside the port, into $NANO.
set -euo pipefail
cd "$(dirname "$0")/.."
NANO=${NANO:-$HOME/.cache/nano-713e562}
mkdir -p build "$(dirname "$NANO")"
nano/clone.sh "$NANO"
V=$NANO/Testing/nano/v2self
cc -O2 $V/run/nanorun.c -o build/nanorun
sed '1,/^-- nano$/d' Bytes/Lookup.lean > build/lookup.lean
rm -f build/lookup.rv
build/nanorun $V/B2.bin build/lookup.lean build/lookup.rv 1024
[ -s build/lookup.rv ]    # nano writes nothing for a program it refuses
.lake/build/bin/simtest lookup build/cases.bin > build/lookup.expected
cat > build/lookup_data.S <<'S'
.globl code, cases, cases_end
.section .text.code, "ax"
.balign 4096
code: .incbin "build/lookup.rv"
.section .rodata
.balign 8
cases: .incbin "build/cases.bin"
cases_end:
S
riscv64-linux-gnu-gcc -O2 -march=rv64gc -mabi=lp64d -mcmodel=medany -ffreestanding -fno-pic -fno-builtin -Wall -static -nostdlib \
  -Wl,--build-id=none -T qemu/link.ld -o build/lookup.elf qemu/start.S qemu/lookup.c build/lookup_data.S
