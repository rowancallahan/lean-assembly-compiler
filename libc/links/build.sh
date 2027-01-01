#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh DIR SOCKDIR: after net/sockets.sh SOCKDIR GNUDIR. Links 2.29 (GPL-2.0-or-later, taken as GPL-2.0; Ubuntu's copy of the author's archive; fetched, not copied), text mode, no TLS, its C unchanged,
# with the library, sock.c and the files in memory, as a program of Linux (net/linux.c): DIR/links. The size is what the box would load, the network's library included.
# -DNO_ASYNC_LOOKUP (Links's own switch): names are looked up in the program itself, no fork.
# Cut, by Links's own generators: the translations, all but English; the code pages, all but ASCII, Latin-1, Latin-9, Windows-1252 and UTF-8 (a page in another one shows wrong letters).
# Kept: the list of public suffixes (188 KB), without it one site could set a cookie for all of co.uk.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; D=$(cd "$1" && pwd); S=$(cd "$2" && pwd); M=${MUSL:?MUSL: the built musl tree}; cd "$D"
[ -f links.tar.bz2 ] || curl -sfL -o links.tar.bz2 http://archive.ubuntu.com/ubuntu/pool/universe/l/links2/links2_2.29.orig.tar.bz2
echo "22aa96c0b38e1a6f8f7ed9d7a4167a47fc37246097759ef6059ecf8f9ead7998  links.tar.bz2" | sha256sum -c --quiet
rm -rf b; mkdir b; tar xf links.tar.bz2 -C b --strip-components 1; cd b
(cd intl && echo english > index.txt && ./gen-intl > ../../intl.log 2>&1); [ "$(grep -c '^static_const struct translation translation_' language.inc)" = 1 ]
(cd Unicode && printf '7bit\n8859_1\n8859_15\ncp1252\nutf_8\n' > index.txt && ./gen-cp > ../../cp.log 2>&1)
CC=musl-gcc CFLAGS="-Os -fPIE -DNO_ASYNC_LOOKUP -fno-stack-protector -fcf-protection=none -U_FORTIFY_SOURCE -D__thread= -D_Thread_local= -ffunction-sections -fdata-sections -fno-asynchronous-unwind-tables" LDFLAGS=-static PKG_CONFIG=false \
  ./configure --disable-graphics --without-ssl --without-libevent --without-gpm --without-zlib --without-brotli --without-zstd --without-bzip2 --without-lzma --without-lzip --without-openmp --without-ipv6 > ../conf.log 2>&1
make -j"$(nproc)" > ../make.log 2>&1
# lwIP and Links both have a mem_free: of the library's side only what is called from outside stays visible
ld -r "$S"/o/*.o -o ../lib.o; objcopy $(for s in _start lb_answer lb_tp _init _fini; do echo "--keep-global-symbol=$s"; done) ../lib.o
ld -static -nostdlib --gc-sections -z noexecstack -s -e _start ./*.o ../lib.o "$M/lib/libc.a" "$(gcc -print-libgcc-file-name)" -o "$D/links"
echo "links: $(stat -c %s "$D/links") bytes"
