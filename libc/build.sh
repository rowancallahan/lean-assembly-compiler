#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh DIR: DIR/musl, musl 1.2.4 with musl.patch, and DIR/sbase; then DIR/{HELLO,ECHO,CAT,WC} for the sandbox and the same for Linux in DIR/linux
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1/linux"; cd "$1"
if [ ! -s musl/lib/libc.a ]; then
  curl -sfL -o musl.tgz https://archive.ubuntu.com/ubuntu/pool/universe/m/musl/musl_1.2.4.orig.tar.gz; echo "7a35eae33d5372a7c0da1188de798726f68825513b7ae3ebe97aaaa52114f039  musl.tgz" | sha256sum -c --quiet
  rm -rf musl; mkdir musl; tar xzf musl.tgz -C musl --strip-components 1; (cd musl; patch -s -p1 < "$H/musl.patch"; CC=gcc CFLAGS="-O2 -fPIE -fno-stack-protector -fcf-protection=none" ./configure --disable-shared; make -j"$(nproc)" lib/libc.a) > musl.log 2>&1
fi
[ -d sbase ] || git clone -q https://github.com/michaelforney/sbase; git -C sbase checkout -q b30fb56804bfed69b45ef0e944d2e029e4d26258
export MUSL=$PWD/musl GUEST=${GUEST:-$H/../guest}; "$H/leanbox-cc" HELLO "$H/hello.c"; gcc -O2 -o linux/hello "$H/hello.c"
cd sbase; for p in echo cat wc; do F=($p.c libutil/{eprintf,concat,writeall,putword,fshut}.c libutf/*.c -I.); "$H/leanbox-cc" "../${p^^}" "${F[@]}"; gcc -w -O2 -o ../linux/$p "${F[@]}"; done
