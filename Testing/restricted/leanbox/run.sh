#!/usr/bin/env bash
# run.sh [PROGRAM.lean] : TEST in QEMU, not a proof. PROGRAM: the decision (default ../Box/Program.lean).
set -euo pipefail
cd "$(dirname "$0")"
H=$PWD; P=$(realpath "${1:-../Box/Program.lean}"); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
V=$H/../../nano/v2self
cc -O2 "$V/run/nanorun.c" -o "$W/nanorun"
sed '/^import/d' "$P" > "$W/p.lean"
"$W/nanorun" "$V/B2.bin" "$W/p.lean" "$W/decide.rv" 1024 2> "$W/log"
CC="riscv64-linux-gnu-gcc -march=rv64imac_zicsr_zifencei -mabi=lp64 -nostdlib -static -fno-pic -mcmodel=medany -Wl,--build-id=none"
for g in guest hostile; do
  $CC $([ $g = guest ] || echo -DHOSTILE) -Wl,-Ttext=0x80400000,-Tbss=0x80401000 guest.S -o "$W/$g.elf"
  riscv64-linux-gnu-objcopy -O binary -j .text "$W/$g.elf" "$W/$g.bin"
  $CC -DDECIDE="\"$W/decide.rv\"" -DGUEST="\"$W/$g.bin\"" -Wl,-T,link.ld kernel.S ../box.S drivers.S -o "$W/$g.sys"
done
python3 -I -c 'import sys
open(sys.argv[1],"wb").write(b"".join((f"this is block {i:02d}\n".encode()*32)[:512] for i in range(16)))' "$W/disk0"
qemu() { timeout 60 qemu-system-riscv64 -M virt -bios none -smp 1 -nographic -monitor none -serial stdio \
  -global virtio-mmio.force-legacy=false -drive file="$W/disk",format=raw,if=none,id=d \
  -device virtio-blk-device,drive=d,bus=virtio-mmio-bus.0 -kernel "$W/$1.sys"; }
for g in guest hostile; do
  cp "$W/disk0" "$W/disk"; echo "== $g"
  status=0; qemu $g > "$W/$g.out" || status=$?
  cat "$W/$g.out"; echo; echo "exit status $status"; echo "$status" > "$W/$g.status"
  python3 -I - "$g" "$W/disk0" "$W/disk" <<'PY'
import sys
g, a, b = sys.argv[1], open(sys.argv[2], "rb").read(), open(sys.argv[3], "rb").read()
changed = [i for i in range(16) if a[512*i:512*i+512] != b[512*i:512*i+512]]
print("blocks changed:", changed)
assert changed == ([4] if g == "guest" else []), "WRONG BLOCKS CHANGED"
if g == "guest": assert b[2048:2560] == a[512:1024]
PY
done
grep -q "ALL OK" "$W/guest.out"; [ "$(cat "$W/guest.status")" = 0 ]
[ "$(cat "$W/hostile.status")" = 107 ]; ! grep -q FAIL "$W/hostile.out"      # store fault: cause 7
echo PASS
