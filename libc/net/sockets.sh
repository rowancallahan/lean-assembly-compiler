#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# sockets.sh DIR GNUDIR: after gnu/build.sh GNUDIR and net/build.sh's lwIP (or this fetches it): busybox's ping and wget, unchanged, with the library and sock.c, as programs of Linux (net/linux.c) in DIR.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); L=$H/..; mkdir -p "$1/o"; D=$(cd "$1" && pwd); G=$(cd "$2" && pwd); export MUSL=${MUSL:-$G/libc/src/musl}
cd "$D"; [ -d lwip ] || git clone -q -c advice.detachedHead=false --depth 1 --branch STABLE-2_2_0_RELEASE https://github.com/lwip-tcpip/lwip lwip
[ "$(git -C lwip rev-parse HEAD)" = 0a0452b2c39bdd91e252aef045c115f88f6ca773 ]
rm -rf bb; mkdir bb; (cd "$G/src/busybox" && make O="$D/bb" allnoconfig > /dev/null)
for o in PING FEATURE_FANCY_PING WGET; do grep -q "^# CONFIG_$o is not set" bb/.config; sed -i "s/^# CONFIG_$o is not set/CONFIG_$o=y/" bb/.config; done
(yes "" || true) | make -C "$G/src/busybox" O="$D/bb" oldconfig > bb.log 2>&1
make -C bb -j"$(nproc)" CC="$L/leanbox-cc" LD=ld CONFIG_EXTRA_CFLAGS="-idirafter $G/src/kernel" applets/built-in.o >> bb.log 2>&1
(cd bb && ld -r --whole-archive $(find . -name lib.a -o -name built-in.o | grep -v '^./scripts/') -o all.o)
I=(-I "$H" -I "$L" -I "$D/lwip/src/include" -I "$L/../guest")
for f in "$L/table.c" "$H/sock.c" "$H/linux.c"; do "$L/leanbox-cc" "${I[@]}" -ffreestanding -fno-builtin -fno-tree-loop-distribute-patterns -mgeneral-regs-only -c "$f" -o "o/$(basename "$f" .c).o"; done
for f in lwip/src/core/*.c lwip/src/core/ipv4/*.c lwip/src/netif/ethernet.c; do "$L/leanbox-cc" "${I[@]}" -c "$f" -o "o/lwip_$(basename "$f" .c).o"; done
for a in ping wget; do ld -static -nostdlib --gc-sections -z noexecstack -e _start bb/all.o o/*.o "$MUSL/lib/libc.a" "$(gcc -print-libgcc-file-name)" -o "$a"; done
ls -l ping | awk '{ print "ping and wget (one file):", $5, "bytes" }'
