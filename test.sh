#!/bin/bash
# SPDX-License-Identifier: GPL-2.0-only
# Builds everything and compares the traces. Needs lake (Lean 4.35.0-rc3), riscv64-linux-gnu-gcc and
# qemu-system-riscv64 in PATH; clones nano (nano/clone.sh).
set -euo pipefail
cd "$(dirname "$0")"
lake build
mkdir -p build
diff Testing/ipc.expected <(.lake/build/bin/simtest ipc)
echo "simulator: ipc trace as expected"
if grep -rnE '\b(sorry|admit|native_decide|axiom|partial|unsafe)\b' --include='*.lean' SEL4 Sim Bytes SimMain.lean; then exit 1; fi
qemu/build.sh > build/qemu.log 2>&1 & a=$!
nano/build.sh & b=$!
wait $a || { cat build/qemu.log; exit 1; }
wait $b
qemu/test.sh
echo "all passed"
