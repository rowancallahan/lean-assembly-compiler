#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# tex.sh DIR MUSLDIR: Knuth's TeX from TeX Live 2023 (web2c; Ubuntu's source archive) and zlib 1.3.1, fetched, not copied, built static with musl: DIR/obj (the objects) and DIR/plain.fmt. Needs /usr/share/texlive for plain.tex and the font metrics.
set -euo pipefail
mkdir -p "$1"; D=$(cd "$1" && pwd); export MUSL=$(cd "$2" && pwd); cd "$D"
printf '#!/bin/sh\ncase "$*" in *print-multiarch*) exit 0;; esac\nexec musl-gcc "$@"\n' > mcc; chmod +x mcc
[ -f src.tar.xz ] || curl -sfL -o src.tar.xz http://archive.ubuntu.com/ubuntu/pool/main/t/texlive-bin/texlive-bin_2023.20230311.66589.orig.tar.xz
echo "04b579bacd8b79275cdf886cca36b89f884666f5ce0cb630f4d779a3826abd76  src.tar.xz" | sha256sum -c --quiet
[ -d src ] || { mkdir src; tar xf src.tar.xz -C src --strip-components 1; }
[ -d z ] || git clone -q -c advice.detachedHead=false --depth 1 --branch v1.3.1 https://github.com/madler/zlib z
[ "$(git -C z rev-parse HEAD)" = 51b7f2abdade71cd9bb0e7a373ef2610ec6f9daf ]
F="-Os -fno-stack-protector -fno-pie -no-pie -fcf-protection=none -U_FORTIFY_SOURCE -D__thread= -D_Thread_local= -ffunction-sections -fdata-sections"
(cd z && CC=$D/mcc CFLAGS="$F" ./configure --static > cfg.log && make -j4 libz.a > mk.log 2>&1)
off=""; for e in etex ptex eptex uptex euptex pdftex xetex aleph hitex mf mflua mfluajit mp pmp upmp luatex luajittex luahbtex luajithbtex synctex; do off="$off --disable-$e"; done
rm -rf obj; mkdir obj; cd obj
PKG_CONFIG=true CC=$D/mcc CPPFLAGS=-I$D/z CFLAGS="$F" LDFLAGS="-static -no-pie -L$D/z" ../src/configure --disable-native-texlive-build --disable-all-pkgs --enable-web2c --enable-tex $off --without-x --disable-shared > ../conf.log 2>&1
make -j"$(nproc)" > ../make.log 2>&1
cd "$D"; mkdir -p ini; cd ini; TEXMFCNF=/usr/share/texlive/texmf-dist/web2c ../obj/texk/web2c/tex -ini -interaction=batchmode '\input plain \dump' > ini.out 2>&1; cp plain.fmt ..
echo "tex: $(stat -c %s ../obj/texk/web2c/tex) bytes, plain.fmt $(stat -c %s ../plain.fmt)"
