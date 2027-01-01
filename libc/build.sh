#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh DIR: the sources, each pinned and unchanged but for musl.patch, are fetched into DIR (musl with Alpine's patches); then DIR/box/NAME for the sandbox and DIR/linux/NAME from the same sources for Linux.
# What it needs is checked first.
set -euo pipefail
trap 'echo "build.sh: failed at line $LINENO; see musl.log, sqlite.log in DIR/src" >&2' ERR
for p in gcc make ld ar objcopy objdump patch sha256sum sha512sum tar xz curl git tclsh; do command -v "$p" > /dev/null || { echo "build.sh: $p is not there" >&2; exit 1; }; done
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"/{box,linux,src}; D=$(cd "$1" && pwd); cd "$D/src"
get() {      # get FOLDER PATH-IN-THE-UBUNTU-ARCHIVE SHA256
  [ -s "$1/.done" ] && return
  curl -sfL -o t "https://archive.ubuntu.com/ubuntu/pool/$2"; echo "$3  t" | sha256sum -c --quiet; rm -rf "$1"; mkdir "$1"; tar xf t -C "$1" --strip-components 1; rm t; echo ok > "$1/.done"; }
get musl universe/m/musl/musl_1.2.6.orig.tar.gz d585fd3b613c66151fc3249e8ed44f77020cb5e6c1e635a616d3f9f82460512a
get lua main/l/lua5.4/lua5.4_5.4.6.orig.tar.gz 7d5ea1b9cb6aa0b59ca3dde1c6adcb57ef83a1ba8e5432c0ecd06bf439b3ad88
get cjson universe/c/cjson/cjson_1.7.18.orig.tar.gz 3aa806844a03442c00769b83e99970be70fbef03735ff898f4811dd03b9f5ee5
get sqlite main/s/sqlite3/sqlite3_3.45.1.orig.tar.xz e32e817f7b4166a301f60b14a711871bfab7d35c1d7e29b585dfc479ae150aa4
if [ ! -s musl/lib/libc.a ]; then
  mkdir -p alpine; while read -r sum p; do      # Alpine's patches, from its aports at a fixed commit, in the order of its APKBUILD; the sums are the APKBUILD's
    curl -sfL -o "alpine/$p" "https://raw.githubusercontent.com/alpinelinux/aports/ee525bf2651af0cd5b7307cad1b6629f5cb60ee5/main/musl/$p"; echo "$sum  alpine/$p" | sha512sum -c --quiet
    patch -s -d musl -p1 < "alpine/$p"
  done <<'SUMS'
a76f79b801497ad994746cf82bb6eaf86f9e1ae646e6819fbae8532a7f4eee53a96ac1d4e789ec8f66aea2a68027b0597f7a579b3369e01258da8accfce41370  handle-aux-at_base.patch
83ec0f774dbb5d4f4d4b917d149ea0ef609d028d18ae7624e90fedda6e3174c91ade93751bfd376adfa2848155110fc4dd02b6790363b98e5395c4787e8731e8  0001-add-stub-for-pthread_mutexattr_setprioceiling.patch
9ef51d5ac37fb24cdd0a86952d88c9f0dcbb318a71762ac0cee44db8c35b5197fd14d5b61059a476d46da79389f002ba29ab5ab2773c4fe256efb1ea6616b448  0001-fix-toctou-race-in-popen-children-s-closing-of-other.patch
6eae45aa82db69bc96386aedf3d1bfe83dfa0a7b4b824326c1c7e1bab31100d635ed0e8930c26a1694697fad59167a42e2b5f3a2ac51b07e36d85f047e268cff  fix-loongarch64-zero-len-extcontext.patch
f7849abeab0e4eab992a80464afa07b9c8aae5cee76040523b9dbc0931435f28ea8f5792b8a4a0cd6d608ac2f37e3225e89afcb3171a0a6df44450ed57cee83b  CVE-2026-6042.patch
a64ab7688d1a85e560b5687783df482d2467a79a74400da5a1601382847d6b4e6a79b7529a8dc80c46ddda8dc2a812f2261557fc8ee98dc3bdf7322761bd6d9c  CVE-2026-40200.patch
f30b0c54150d71ef3250d9683c33447777a1853d61e32f2bff8bb506a11f74c2afab46f17f977de216197f5268dd931c722447e086d6c8967113fab6be18fe75  fstatat-null.patch
639bc8d43e063460e0f7316e3e8239453ceaec5ad1d3f72c997c351c32aedffa16026f7e1d8ce692ebc3df96f3b53dee40ed36f8db2231f4843bb1099fbbe949  adjust-paths.patch
df73a35b9da531021ad5b1a6aad12b9d8d69de2bed7fc91b1156d9727476ab25c0d3c2341d60488152ee8ccbddb83786e91fff950cdb177b9b04673da98fdc4e  CVE-2026-107891.patch
c4db3c35bbf89624f3a5f806456e6d707b137f44629a8ffdc371e35a12aee328f7485759d62265a2b6ad5602a5f915def1304dc14133403b0ab130f1bbec2463  CVE-2026-107891-2.patch
8cd89cb651750fc030dea445fa55e57121322b20508578234649a5e8d5f35c660aa6ea3de23131413c0dc65b27b411070b00be1f5a11c8802c35a6009d2c2207  OVE-20261229-0001.patch
SUMS
  (cd musl; patch -s -p1 < "$H/musl.patch"; CC=gcc CFLAGS="-O2 -fPIE -fno-stack-protector -fcf-protection=none" ./configure --disable-shared; make -j"$(nproc)" lib/libc.a) > musl.log 2>&1
fi
[ -s sqlite/shell.c ] || (cd sqlite && ./configure && make sqlite3.c shell.c) > sqlite.log 2>&1
[ -d sbase ] || git clone -q https://github.com/michaelforney/sbase; git -C sbase checkout -q b30fb56804bfed69b45ef0e944d2e029e4d26258
export MUSL=$D/src/musl; CC=$H/leanbox-cc
both() {      # both NAME-IN-THE-BOX OPTIONS-AND-FILES..
  local n=$1; shift; "$CC" -o "$D/box/$n" "$@"; gcc -w -O2 -o "$D/linux/$n" "$@" -lm; }
both HELLO "$H/hello.c"; both EDGE "$H/edge.c"; both MAY "$H/may.c"
(cd sbase; U=(libutil/*.c libutf/*.c -I.); mkdir -p ../obj; for f in libutil/*.c libutf/*.c; do "$CC" -c -I. "$f" -o "../obj/$(basename "$f" .c).o"; done; ar rcs ../libutil.a ../obj/*.o
 for p in basename cat cksum cmp comm cut dirname echo expand expr false find fold grep head join md5sum nl ls od paste printf rev sed seq sha1sum sha256sum sort strings tail tee tr true tsort unexpand uniq uuencode wc; do
   n=${p^^}; [ $p = sha256sum ] && n=SHA256
   "$CC" -o "$D/box/$n" -I. $p.c ../libutil.a; gcc -w -O2 -o "$D/linux/$n" $p.c "${U[@]}"; done)
both LUA '-Dluai_makeseed(L)=0' -I lua/src $(ls lua/src/*.c | grep -v '/luac\.c')
both CJSON -I cjson cjson/test.c cjson/cJSON.c
both SQLITE -Os -DSQLITE_THREADSAFE=0 -DSQLITE_OMIT_LOAD_EXTENSION -DSQLITE_MAX_MMAP_SIZE=0 -I sqlite sqlite/sqlite3.c sqlite/shell.c
