#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# vi.sh DIR GNUDIR: after gnu/build.sh GNUDIR: DIR/vi, busybox's objects as they are, linked with the terminal (vi_host.c). MUSL as for leanbox-cc.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; G=$(cd "$2" && pwd)
MUSL=${MUSL:-$G/libc/src/musl} "$H/../leanbox-cc" -I"$H" -I"$H/.." -I"$H/../../guest" -o "$1/vi" "$G/src/obj-box/all.o" "$H/vi_host.c" "$H/term.c" -Wl,--wrap=strerror
