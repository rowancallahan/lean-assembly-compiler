#!/usr/bin/env bash
# b2g5_k48.sh [B2.bin] : does a G5-capable B2 (default: keep_round1_g5's Testing/nano/v2self/B2.bin) compile nk + k48?
# Ownership (o41) included. PASS, or FAIL with the rejected op arms. Needs riscv64-linux-gnu-gcc, qemu-riscv64.
set -euo pipefail
R=$(cd "$(dirname "$0")/../../.." && pwd); cd "$R"; W=$(mktemp -d)
B=${1:-}; [ -n "$B" ] || { git show origin/keep_round1_g5:Testing/nano/v2self/B2.bin > "$W/B2g5.bin"; B="$W/B2g5.bin"; }
riscv64-linux-gnu-gcc -O2 -static Testing/nano/v2self/run/shim/shim_rv.c -o "$W/shim_rv"
python3 -I Testing/depfree/fe/extract_nk.py "$W/nk_src.lean"
python3 -I Testing/depfree/own/b2g5_k48.py "$W" "$B"
