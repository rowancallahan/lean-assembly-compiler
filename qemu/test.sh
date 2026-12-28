#!/bin/bash
# SPDX-License-Identifier: GPL-2.0-only
# Runs both systems on QEMU and compares with the simulator. After qemu/build.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
run() { timeout 30 qemu-system-riscv64 -machine virt -bios none -display none -monitor none -serial stdio -icount shift=0 \
  -kernel build/$1.elf < /dev/null > build/$1.out; }   # timeout stops its own child
run ipc & a=$!
run spin & b=$!
wait $a; wait $b
diff Testing/ipc.expected <(grep -v '^#' build/ipc.out)
echo "QEMU: the ipc trace is the simulator's; $(grep '^#' build/ipc.out)"
grep '^R ' build/spin.out | cut -c3- > build/replay.in
[ "$(wc -l < build/replay.in)" = 60 ]
[ "$(grep -o '^K 1 0x0 -> 0x[0-9a-f]*' build/spin.out | cut -d' ' -f5 | uniq | head -5 | tr '\n' ' ')" = "0x10400 0x10800 0x10c00 0x10400 0x10800 " ]
diff <(.lake/build/bin/simtest replay build/replay.in) <(grep '^[Kb]' build/spin.out)
echo "QEMU: 60 timer interrupts, threads in turn, each as the simulator says from the same registers; $(grep '^#' build/spin.out)"
