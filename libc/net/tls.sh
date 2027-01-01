#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# tls.sh DIR: after libc/build.sh DIR. OpenSSL at the commit that Axiom's lean-openssl names (Apache-2.0, fetched, not copied) for the sandbox and for Linux; tls.c on both: DIR/net/tls.box (only its size: too large for LeanBox) and DIR/net/tls.linux, which is run. About 2 minutes on 4 cores.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); D=$(cd "$1" && pwd); export MUSL=$D/src/musl; [ -s "$MUSL/lib/libc.a" ]; C=2f4e3a5fec05394068cfa7379890ab552483a8a6; mkdir -p "$D/net" "$D/src"; cd "$D/src"
[ -d openssl/.git ] || { git init -q openssl; git -C openssl fetch -q --depth 1 https://github.com/openssl/openssl $C; git -C openssl checkout -q FETCH_HEAD; }
[ "$(git -C openssl rev-parse HEAD)" = $C ]
# a link without the 1 MiB limit, to learn the size
rm -rf big; cp -r "$H/.." big; sed -i '/ASSERT(file_end/d' big/libc.ld; export GUEST=$H/../../guest
rm -rf ossl-box ossl-linux; cp -r openssl ossl-box; cp -r openssl ossl-linux
OPTS="no-shared no-threads no-asm no-sock no-dso no-engine no-module no-posix-io no-autoload-config no-secure-memory no-ui-console no-deprecated no-legacy no-dtls no-quic no-ssl3 no-tls1 no-tls1_1 no-tls1_2 no-comp no-cmp no-cms no-ct no-ocsp no-srp no-psk no-ts no-aria no-bf no-camellia no-cast no-des no-idea no-md4 no-rc2 no-rc4 no-rc5 no-seed no-sm2 no-sm3 no-sm4 no-whirlpool no-rmd160 no-siphash no-slh-dsa no-ml-dsa no-scrypt no-http no-cached-fetch no-err no-tests no-apps no-docs"
(cd ossl-box; CC=$D/src/big/leanbox-cc ./Configure linux-x86_64 $OPTS -Os > conf.log 2>&1; make -j"$(nproc)" build_libs > make.log 2>&1)
(cd ossl-linux; ./Configure linux-x86_64 no-shared no-docs no-apps no-tests > conf.log 2>&1; make -j"$(nproc)" build_libs > make.log 2>&1)
python3 "$H/cert.py" "$D/net"
big/leanbox-cc -o "$D/net/tls.box" -DTEST_RANDOM -I ossl-box/include -I "$D/net" "$H/tls.c" ossl-box/libssl.a ossl-box/libcrypto.a
gcc -O2 -I ossl-linux/include -I "$D/net" "$H/tls.c" ossl-linux/libssl.a ossl-linux/libcrypto.a -o "$D/net/tls.linux"
"$D/net/tls.linux"
