#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh DIR: busybox as Alpine ships it (its version, patches and config), with the applets that a box cannot serve switched off: DIR/box/BUSYBOX for the sandbox, DIR/linux/busybox from the same source and config for this Linux.
# Nothing of busybox or Alpine goes into the repository, and no compiled program.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"/{src,box,linux,test}; D=$(cd "$1" && pwd)
APORTS=ee525bf2651af0cd5b7307cad1b6629f5cb60ee5      # Alpine 3.25-stable
V=1.38.0 SUM=ba3866f0a9ceabafe8c4d43afaf031bc5554742903b3d08e59a8592351dc09c6e091bb0cd2852b3ed1e79e841de871bac4dc48d9bb1cef9309c3f8495aba0d00      # sha512, the same in Alpine's APKBUILD
[ -s "$D/libc/src/musl/lib/libc.a" ] || "$H/../libc/build.sh" "$D/libc" > "$D/libc.log" 2>&1
export MUSL=$D/libc/src/musl
export KCONFIG_NOTIMESTAMP=1      # no time of the build in the texts
cd "$D/src"
if [ ! -s aports/.done ]; then
  rm -rf aports; git init -q aports; git -C aports sparse-checkout set main/busybox
  git -C aports fetch -q --depth 1 --filter=blob:none https://github.com/alpinelinux/aports "$APORTS"; git -C aports checkout -q FETCH_HEAD; touch aports/.done
fi
A=$D/src/aports/main/busybox
[ -s busybox.tar.bz2 ] || curl -sfL -o busybox.tar.bz2 "http://archive.ubuntu.com/ubuntu/pool/main/b/busybox/busybox_$V.orig.tar.bz2"
echo "$SUM  busybox.tar.bz2" | sha512sum -c --quiet
if [ ! -s busybox/.done ]; then
  rm -rf busybox; mkdir busybox; tar xjf busybox.tar.bz2 -C busybox --strip-components 1
  for p in "$A"/*.patch; do patch -d busybox -p1 -s --no-backup-if-mismatch < "$p"; done; touch busybox/.done
fi
# the config: Alpine's, then our changes
sed 's/#.*//' "$H/busybox.applets" | tr -s ' \n' '\n' | grep . | tr a-z A-Z | sort -u > keep
grep -rhoE '^//applet: *IF_[A-Z0-9_]+\(' busybox --include='*.c' | grep -oE 'IF_[A-Z0-9_]+\($' | sed 's/^IF_//; s/($//' | grep -v '^NOT_' | sort -u > applets
comm -23 applets keep > off
for q in box linux; do
  rm -rf "obj-$q"; mkdir "obj-$q"; cp "$A/busyboxconfig" "obj-$q/.config"
  sed -i -E "$(sed 's/.*/s\/^CONFIG_&=.*\/# CONFIG_& is not set\/;/' off)" "obj-$q/.config"
  # switched on although Alpine has them off (Alpine uses GNU tools there, or does not ship them)
  for o in PATCH ED BASE32 CRC32 TSORT VI; do sed -i -E "s/^# CONFIG_$o is not set/CONFIG_$o=y/" "obj-$q/.config"; done
  for o in STATIC SH_NOFORK FEATURE_SH_STANDALONE; do sed -i -E "s/^# CONFIG_(FEATURE_)?$o is not set/CONFIG_\1$o=y/" "obj-$q/.config"; done
  for o in PIE FEATURE_UTMP FEATURE_WTMP FEATURE_SUID SELINUX; do sed -i "s/^CONFIG_$o=y/# CONFIG_$o is not set/" "obj-$q/.config"; done
  (yes '' || true) | make -C busybox O="$D/src/obj-$q" oldconfig > "obj-$q.log" 2>&1
done
# the kernel's own headers, which Alpine has too (linux-headers): only these three folders, nothing of glibc
mkdir -p kernel; ln -sfn /usr/include/linux kernel/linux; ln -sfn /usr/include/x86_64-linux-gnu/asm kernel/asm; ln -sfn /usr/include/asm-generic kernel/asm-generic
# for Linux with musl, as Alpine is (musl-gcc of this system)
make -C obj-linux -j"$(nproc)" CC=musl-gcc CONFIG_EXTRA_CFLAGS="-idirafter $D/src/kernel" busybox >> obj-linux.log 2>&1; cp obj-linux/busybox "$D/linux/"
# for the box: all objects, then the link of leanbox-cc in place of busybox's own
make -C obj-box -j"$(nproc)" CC="$H/../libc/leanbox-cc" LD=ld CONFIG_EXTRA_CFLAGS="-idirafter $D/src/kernel" applets/built-in.o >> obj-box.log 2>&1
ld -r --whole-archive $(find obj-box -name lib.a -o -name built-in.o | grep -v '^obj-box/scripts/') -o obj-box/all.o
"$H/../libc/leanbox-cc" -o "$D/box/busybox" obj-box/all.o
# for the tests: the same objects, and in front of main a reader of words from a file (args.c)
objcopy --redefine-sym main=bb_main obj-box/all.o obj-box/renamed.o
"$H/../libc/leanbox-cc" -o "$D/test/busybox" obj-box/renamed.o "$H/args.c"
# the One True AWK (its own licence, src/LICENSE; second edition), at a fixed commit: a second awk beside busybox's
NAWK=72e9b56caddb4a6f8d1405315a5183c26b8650a4
if [ ! -s "$D/src/nawk/.done" ]; then
  rm -rf "$D/src/nawk"; git init -q "$D/src/nawk"; git -C "$D/src/nawk" fetch -q --depth 1 https://github.com/onetrueawk/awk "$NAWK"; git -C "$D/src/nawk" checkout -q FETCH_HEAD; touch "$D/src/nawk/.done"
fi
cd "$D/src/nawk"
bison -d -o awkgram.tab.c awkgram.y; gcc -o maketab maketab.c; ./maketab awkgram.tab.h > proctab.c
N=(awkgram.tab.c proctab.c b.c main.c parse.c tran.c lib.c run.c lex.c math.c)
musl-gcc -O2 -o "$D/linux/nawk" "${N[@]}" -lm
"$H/../libc/leanbox-cc" -Os -o "$D/box/nawk" "${N[@]}" -lm
