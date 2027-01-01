#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh DIR: the sources, each pinned and unchanged but for musl.patch, are fetched into DIR; then DIR/box/NAME for the sandbox and DIR/linux/NAME from the same sources for Linux.
# What it needs is checked first.
set -euo pipefail
trap 'echo "build.sh: failed at line $LINENO; see musl.log, sqlite.log in DIR/src" >&2' ERR
for p in gcc make ld ar objcopy objdump patch sha256sum tar xz curl git tclsh; do command -v "$p" > /dev/null || { echo "build.sh: $p is not there" >&2; exit 1; }; done
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"/{box,linux,src}; D=$(cd "$1" && pwd); cd "$D/src"
get() {      # get FOLDER PATH-IN-THE-UBUNTU-ARCHIVE SHA256
  [ -s "$1/.done" ] && return
  curl -sfL -o t "https://archive.ubuntu.com/ubuntu/pool/$2"; echo "$3  t" | sha256sum -c --quiet; rm -rf "$1"; mkdir "$1"; tar xf t -C "$1" --strip-components 1; rm t; echo ok > "$1/.done"; }
get musl universe/m/musl/musl_1.2.4.orig.tar.gz 7a35eae33d5372a7c0da1188de798726f68825513b7ae3ebe97aaaa52114f039
get lua main/l/lua5.4/lua5.4_5.4.6.orig.tar.gz 7d5ea1b9cb6aa0b59ca3dde1c6adcb57ef83a1ba8e5432c0ecd06bf439b3ad88
get cjson universe/c/cjson/cjson_1.7.18.orig.tar.gz 3aa806844a03442c00769b83e99970be70fbef03735ff898f4811dd03b9f5ee5
get sqlite main/s/sqlite3/sqlite3_3.45.1.orig.tar.xz e32e817f7b4166a301f60b14a711871bfab7d35c1d7e29b585dfc479ae150aa4
if [ ! -s musl/lib/libc.a ]; then
  (cd musl; patch -s -p1 < "$H/musl.patch"; CC=gcc CFLAGS="-O2 -fPIE -fno-stack-protector -fcf-protection=none" ./configure --disable-shared; make -j"$(nproc)" lib/libc.a) > musl.log 2>&1
fi
[ -s sqlite/shell.c ] || (cd sqlite && ./configure && make sqlite3.c shell.c) > sqlite.log 2>&1
[ -d sbase ] || git clone -q https://github.com/michaelforney/sbase; git -C sbase checkout -q b30fb56804bfed69b45ef0e944d2e029e4d26258
export MUSL=$D/src/musl; CC=$H/leanbox-cc
both() {      # both NAME-IN-THE-BOX OPTIONS-AND-FILES..
  local n=$1; shift; "$CC" -o "$D/box/$n" "$@"; gcc -w -O2 -o "$D/linux/$n" "$@" -lm; }
both HELLO "$H/hello.c"; both EDGE "$H/edge.c"
(cd sbase; U=(libutil/*.c libutf/*.c -I.); mkdir -p ../obj; for f in libutil/*.c libutf/*.c; do "$CC" -c -I. "$f" -o "../obj/$(basename "$f" .c).o"; done; ar rcs ../libutil.a ../obj/*.o
 for p in basename cat cksum cmp comm cut dirname echo expand expr false find fold grep head join md5sum nl ls od paste printf rev sed seq sha1sum sha256sum sort strings tail tee tr true tsort unexpand uniq uuencode wc; do
   n=${p^^}; [ $p = sha256sum ] && n=SHA256
   "$CC" -o "$D/box/$n" -I. $p.c ../libutil.a; gcc -w -O2 -o "$D/linux/$n" $p.c "${U[@]}"; done)
both LUA '-Dluai_makeseed(L)=0' -I lua/src $(ls lua/src/*.c | grep -v '/luac\.c')
both CJSON -I cjson cjson/test.c cjson/cJSON.c
both SQLITE -Os -DSQLITE_THREADSAFE=0 -DSQLITE_OMIT_LOAD_EXTENSION -DSQLITE_MAX_MMAP_SIZE=0 -I sqlite sqlite/sqlite3.c sqlite/shell.c
