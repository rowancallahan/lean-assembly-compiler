#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
# qemu.sh SYSTEM.elf DISK : run it. The exit status is 0 after the last program, 99 if our code gave up.
exec timeout 20 qemu-system-aarch64 -M virt,gic-version=2 -cpu "${CPU:-cortex-a76}" -smp 1 -m 2G -nic none \
  -nographic -monitor none -serial stdio -semihosting-config enable=on,target=native \
  -global virtio-mmio.force-legacy=false -drive file="$2",format=raw,if=none,id=d \
  -device virtio-blk-device,drive=d,bus=virtio-mmio-bus.0 -kernel "$1"
