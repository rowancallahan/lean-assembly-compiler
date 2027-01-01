#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh DIR: after libc/build.sh DIR. Also KEYGEN (dropbearkey). Fetches lwIP and Dropbear at fixed commits into DIR/src, and builds for the sandbox (DIR/net/box) and for Linux (DIR/net/linux): LOOP (lwIP), CRYPTO (Dropbear's), DBCLIENT.
set -euo pipefail
trap 'echo "net/build.sh: failed at line $LINENO; see DIR/src/dropbear-*/log" >&2' ERR
H=$(cd "$(dirname "$0")" && pwd); D=$(cd "$1" && pwd); export MUSL=$D/src/musl; L=$H/../leanbox-cc; [ -s "$MUSL/lib/libc.a" ]; mkdir -p "$D/net/box" "$D/net/linux"; cd "$D/src"
get() { [ -d "$1" ] || git clone -q -c advice.detachedHead=false --depth 1 --branch "$3" "$2" "$1"; [ "$(git -C "$1" rev-parse HEAD)" = "$4" ]; }
get lwip https://github.com/lwip-tcpip/lwip STABLE-2_2_0_RELEASE 0a0452b2c39bdd91e252aef045c115f88f6ca773
get dropbear https://github.com/mkj/dropbear DROPBEAR_2026.95 c83774d6d8271172def0d430af521b4605133e0d
W=(-I "$H" -I lwip/src/include "$H/loop.c" lwip/src/core/*.c lwip/src/core/ipv4/*.c lwip/src/netif/ethernet.c)
"$L" -o "$D/net/box/LOOP" "${W[@]}"; gcc -w -O2 -o "$D/net/linux/LOOP" "${W[@]}"
for t in box linux; do
  rm -rf dropbear-$t; cp -r dropbear dropbear-$t
  (cd dropbear-$t; if [ $t = box ]; then CC=$L ./configure --host=x86_64-pc-linux-musl --disable-zlib --disable-harden; else ./configure --disable-zlib --disable-harden; fi; make -j"$(nproc)" PROGRAMS="dbclient dropbearkey") > log.$t 2>&1
  mv log.$t dropbear-$t/log; cp dropbear-$t/dbclient "$D/net/$t/DBCLIENT"; cp dropbear-$t/dropbearkey "$D/net/$t/KEYGEN"
  O=dropbear-$t; C=$O/libtomcrypt/src; F=(-DLTC_SOURCE -DLTC_TEST -I $O -I $O/src -I $O/libtomcrypt/src/headers -I $O/libtommath "$H/crypto.c" $C/hashes/sha2/{sha256,sha384,sha512}.c $C/mac/{hmac/hmac,poly1305/poly1305}_test.c $C/stream/chacha/chacha_test.c $C/ciphers/aes/aes.c $C/modes/ctr/ctr_test.c $O/obj/curve25519.o $O/obj/dbhelpers.o $O/obj/dbmalloc.o $O/libtomcrypt/libtomcrypt.a $O/libtommath/libtommath.a)      # the sources with a test, made again with the test in them
  if [ $t = box ]; then "$L" -o "$D/net/box/CRYPTO" "${F[@]}"; else gcc -w -O2 -o "$D/net/linux/CRYPTO" "${F[@]}"; fi
done
# HACL*: its C as distributed, MIT
[ -d hacl ] || { git clone -q --filter=blob:none --sparse https://github.com/hacl-star/hacl-star hacl; git -C hacl sparse-checkout set dist/gcc-compatible dist/karamel; }
git -C hacl checkout -q f557259007db9933442dde10aa995c1b00bd3446
G=hacl/dist/gcc-compatible; (cd $G && ./configure > /dev/null)
C=(-I $G -I hacl/dist/karamel/include -I hacl/dist/karamel/krmllib/dist/minimal "$H/hacl.c" $G/{Hacl_AEAD_Chacha20Poly1305,Hacl_Chacha20,Hacl_MAC_Poly1305,Hacl_Curve25519_51,Hacl_Ed25519,Hacl_Hash_SHA2}.c)
"$L" -o "$D/net/box/HACL" "${C[@]}"; gcc -w -O2 -o "$D/net/linux/HACL" "${C[@]}"
