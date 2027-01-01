#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
# build.sh OUT GUEST.S [SED]: the system as leanbox/run.sh builds it, with this program in the window;
# SED changes drivers.S (a planted mistake).
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); W=$(mkdir -p "$1" && cd "$1" && pwd); G=$(realpath "$2"); L=$H/../leanbox
V=$H/../../nano/v2self
cc -O2 "$V/run/nanorun.c" -o "$W/nanorun"
sed '/^import/d' "$H/../Box/Program.lean" > "$W/p.lean"
"$W/nanorun" "$V/B2.bin" "$W/p.lean" "$W/decide.rv" 1024 2> "$W/log"
CC="riscv64-linux-gnu-gcc -march=rv64imac_zicsr_zifencei -mabi=lp64 -nostdlib -static -fno-pic -mcmodel=medany -Wl,--build-id=none"
$CC -I "$L" -Wl,-Ttext=0x80400000,-Tbss=0x80401000 "$G" -o "$W/g.elf"
riscv64-linux-gnu-objcopy -O binary -j .text "$W/g.elf" "$W/g.bin"
sed "${3:-}" "$L/drivers.S" > "$W/drivers.S"
[ -z "${3:-}" ] || ! cmp -s "$L/drivers.S" "$W/drivers.S" || { echo "nothing planted: $3"; exit 1; }
$CC -DDECIDE="\"$W/decide.rv\"" -DGUEST="\"$W/g.bin\"" -Wl,-T,"$L/link.ld" "$L/kernel.S" "$H/../box.S" "$W/drivers.S" -o "$W/k.elf"
