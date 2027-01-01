#!/usr/bin/env bash
# alike.sh : TEST in QEMU, not a proof. The same system and program on two disks that differ only in
# blocks the program may not read (8..15): the same bytes shown, the same end, the same blocks 0..7.
set -euo pipefail
cd "$(dirname "$0")"
H=$PWD; P=$H/../Box/Program.lean; W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
V=$H/../../nano/v2self
cc -O2 "$V/run/nanorun.c" -o "$W/nanorun"
sed '/^import/d' "$P" > "$W/p.lean"
"$W/nanorun" "$V/B2.bin" "$W/p.lean" "$W/decide.rv" 1024 2> "$W/log"
CC="riscv64-linux-gnu-gcc -march=rv64imac_zicsr_zifencei -mabi=lp64 -nostdlib -static -fno-pic -mcmodel=medany -Wl,--build-id=none"
$CC -Wl,-Ttext=0x80400000,-Tbss=0x80401000 guest.S -o "$W/guest.elf"
riscv64-linux-gnu-objcopy -O binary -j .text "$W/guest.elf" "$W/guest.bin"
$CC -DDECIDE="\"$W/decide.rv\"" -DGUEST="\"$W/guest.bin\"" -Wl,-T,link.ld kernel.S ../box.S drivers.S -o "$W/sys"
python3 -I - "$W" <<'PY'
import sys
block = lambda i, s: (f"{s} block {i:02d}\n".encode() * 32)[:512]
open(sys.argv[1] + "/a", "wb").write(b"".join(block(i, "this is") for i in range(16)))
open(sys.argv[1] + "/b", "wb").write(b"".join(block(i, "this is" if i < 8 else "hidden!") for i in range(16)))
PY
! cmp -s "$W/a" "$W/b"
for d in a b; do
  status=0; timeout 60 qemu-system-riscv64 -M virt -bios none -smp 1 -nographic -monitor none -serial stdio \
    -global virtio-mmio.force-legacy=false -drive file="$W/$d",format=raw,if=none,id=d \
    -device virtio-blk-device,drive=d,bus=virtio-mmio-bus.0 -kernel "$W/sys" > "$W/$d.out" || status=$?
  echo "$status" > "$W/$d.status"
done
cat "$W/a.out"
cmp "$W/a.out" "$W/b.out"; cmp "$W/a.status" "$W/b.status"; cmp <(head -c 4096 "$W/a") <(head -c 4096 "$W/b")
grep -q "ALL OK" "$W/a.out"; [ "$(cat "$W/a.status")" = 0 ]
echo "PASS: two disks, the same output and end"
