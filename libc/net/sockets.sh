#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# sockets.sh DIR GNUDIR: after gnu/build.sh GNUDIR and net/build.sh's lwIP (or this fetches it): busybox's ping and wget and curl (HTTP only), unchanged, with the library and sock.c, as programs of Linux (net/linux.c) in DIR.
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
# curl, HTTP only: its own build (cmake, with this Linux's musl headers), then its objects with our library. curl's licence is its own, like MIT
[ -d curlsrc ] || git clone -q -c advice.detachedHead=false --depth 1 --branch curl-8_24_0 https://github.com/curl/curl curlsrc
[ "$(git -C curlsrc rev-parse HEAD)" = e84766b621302deca6061aa5687a24e73bfaabbe ]
off=""; for o in PROXY MIME FORM_API NETRC HSTS ALTSVC DOH PROGRESS_METER VERBOSE_STRINGS AWS DIGEST_AUTH KERBEROS_AUTH NEGOTIATE_AUTH BEARER_AUTH GETOPTIONS LIBCURL_OPTION BINDLOCAL SHUFFLE_DNS SOCKETPAIR HEADERS_API PARSEDATE COOKIES; do off="$off -DCURL_DISABLE_$o=ON"; done
rm -rf cb; cmake -S curlsrc -B cb -DCMAKE_C_COMPILER=musl-gcc -DCMAKE_BUILD_TYPE=MinSizeRel -DCMAKE_C_FLAGS="-fno-pie -fno-stack-protector -fcf-protection=none -U_FORTIFY_SOURCE -D__thread= -D_Thread_local= -ffunction-sections -fdata-sections -fno-asynchronous-unwind-tables" \
  -DCMAKE_EXE_LINKER_FLAGS=-static -DBUILD_SHARED_LIBS=OFF -DHTTP_ONLY=ON -DCURL_ENABLE_SSL=OFF -DENABLE_THREADED_RESOLVER=OFF -DENABLE_IPV6=OFF -DCURL_ZLIB=OFF -DCURL_BROTLI=OFF -DCURL_ZSTD=OFF -DCURL_USE_LIBPSL=OFF -DUSE_LIBIDN2=OFF -DUSE_NGHTTP2=OFF -DCURL_USE_LIBSSH2=OFF -DENABLE_CURL_MANUAL=OFF $off > curl.log 2>&1
make -C cb -j"$(nproc)" >> curl.log 2>&1
for a in ping wget; do ld -static -nostdlib --gc-sections -z noexecstack -e _start bb/all.o o/*.o "$MUSL/lib/libc.a" "$(gcc -print-libgcc-file-name)" -o "$a"; done
ld -static -nostdlib --gc-sections -z noexecstack -s -e _start $(find cb/src -name "*.o") cb/lib/libcurl.a o/*.o "$MUSL/lib/libc.a" "$(gcc -print-libgcc-file-name)" -o curl
ls -l curl | awk '{ print "curl:", $5, "bytes" }'
ls -l ping | awk '{ print "ping and wget (one file):", $5, "bytes" }'
