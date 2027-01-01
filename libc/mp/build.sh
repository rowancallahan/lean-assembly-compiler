#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh DIR MUSLDIR: MicroPython 1.30.0 (MIT, Copyright (c) 2013-2026 Damien P. George; fetched, not copied), the standard variant of its unix port, its C unchanged:
# DIR/micropython for the box (leanbox-cc --memfiles), DIR/linux/micropython the same source and settings for this Linux. MUSLDIR: the musl tree that libc/build.sh made. The tests' scripts are in DIR/src/tests.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1/linux"; D=$(cd "$1" && pwd); export MUSL=$(cd "$2" && pwd); export GUEST=$H/../../guest
[ -d "$D/src" ] || git clone -q -c advice.detachedHead=false --depth 1 --branch v1.30.0 https://github.com/micropython/micropython "$D/src"
[ "$(git -C "$D/src" rev-parse HEAD)" = f96cd97824d6b037593a27a8a39709ccb8df538b ]
make -C "$D/src/ports/unix" VARIANT=standard submodules > "$D/sub.log" 2>&1
make -C "$D/src/mpy-cross" -j"$(nproc)" > "$D/mpy-cross.log" 2>&1
S=(VARIANT=standard MICROPY_PY_THREAD=0 MICROPY_PY_FFI=0 MICROPY_PY_SSL=0 MICROPY_PY_BTREE=0 MICROPY_PY_SOCKET=0)
make -C "$D/src/ports/unix" -j"$(nproc)" "${S[@]}" BUILD="$D/obj-box" CC="$H/../leanbox-cc --memfiles" STRIP=true SIZE=true > "$D/box.log" 2>&1; cp "$D/obj-box/micropython" "$D/micropython"
make -C "$D/src/ports/unix" -j"$(nproc)" "${S[@]}" BUILD="$D/obj-linux" CC=musl-gcc LDFLAGS_EXTRA=-static CFLAGS_EXTRA=-U_FORTIFY_SOURCE > "$D/linux.log" 2>&1; cp "$D/obj-linux/micropython" "$D/linux/micropython"
# the prompt, with keys and an own screen (term/host.c): DIR/repl/micropython by the requests that the system does not have yet, DIR/repl-script/micropython with keys from a script
T=$H/../term
for v in repl repl-script; do mkdir -p "$D/$v"; "$H/../leanbox-cc" --memfiles -I"$T" -I"$H/.." -I"$GUEST" $([ $v = repl-script ] && echo -DKEY_SCRIPT) $(find "$D/obj-box" -name '*.o') "$T/host.c" "$T/term.c" -o "$D/$v/micropython"; done
echo "micropython for the box: $(stat -c %s "$D/micropython") bytes"
