#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# vi.sh DIR GNUDIR: after gnu/build.sh GNUDIR: busybox's objects as they are, linked with the terminal (vi_host.c): DIR/vi with the requests, DIR/script/vi with keys from a script. MUSL as for leanbox-cc.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; G=$(cd "$2" && pwd)
build() { MUSL=${MUSL:-$G/libc/src/musl} "$H/../leanbox-cc" -I"$H" -I"$H/.." -I"$H/../../guest" "$@" "$G/src/obj-box/all.o" "$H/vi_host.c" "$H/host.c" "$H/term.c" -Wl,--wrap=strerror; }
mkdir -p "$1/script"; build -o "$1/vi"; build -DKEY_SCRIPT -o "$1/script/vi"
