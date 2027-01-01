#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh DIR MUSLDIR: QuickJS 0.19.0 (quickjs-ng, MIT; fetched, not copied), its C unchanged: DIR/qjs for the box, DIR/linux/qjs from the same source for this Linux. MUSLDIR: the musl tree that libc/build.sh made
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1/linux" "$1/obj"; D=$(cd "$1" && pwd); export MUSL=$(cd "$2" && pwd) CC=$H/../leanbox-cc D
C=56499f410f593162fe2b64c782ca684fe0a3617d
[ -d "$D/src" ] || { git init -q "$D/src"; git -C "$D/src" fetch -q --depth 1 https://github.com/quickjs-ng/quickjs $C; git -C "$D/src" checkout -q FETCH_HEAD; }
[ "$(git -C "$D/src" rev-parse HEAD)" = $C ]
[ -s "$D/zod.mjs" ] || { curl -sSfL https://registry.npmjs.org/zod/-/zod-3.23.8.tgz | tar xzO package/lib/index.mjs > "$D/zod.mjs"; }      # MIT, for the test
[ -s "$D/diff.js" ] || { curl -sSfL https://registry.npmjs.org/diff/-/diff-5.2.0.tgz | tar xzO package/dist/diff.js > "$D/diff.js"; }      # BSD-3-Clause, for the test
cd "$D/src"; F=(dtoa.c libregexp.c libunicode.c quickjs.c quickjs-libc.c qjs.c gen/repl.c gen/standalone.c)
printf '%s\n' "${F[@]}" | xargs -P4 -I{} sh -c '"$CC" -Os -w -D_GNU_SOURCE -DQJS_BUILD_LIBC -DJS_HAVE_THREADS=0 -I. -c {} -o "$D/obj/$(basename {} .c).o"'
"$CC" -Wl,--wrap=clock_gettime -Wl,--wrap=gettimeofday --memfiles -o "$D/qjs" "$D"/obj/*.o "$H/clock.c"
gcc -Os -w -D_GNU_SOURCE -DQJS_BUILD_LIBC -I. "${F[@]}" -o "$D/linux/qjs" -lm -lpthread
