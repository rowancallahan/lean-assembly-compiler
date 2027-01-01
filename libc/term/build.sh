#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh DIR: busybox 1.36.1 (GPL-2.0-only, fetched, not copied), only vi and less, for Linux as DIR/busybox; and DIR/dump, term.c as a program.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; D=$(cd "$1" && pwd); cd "$D"
curl -sfL -o bb.tar.bz2 https://archive.ubuntu.com/ubuntu/pool/main/b/busybox/busybox_1.36.1.orig.tar.bz2
echo "b8cc24c9574d809e7279c3be349795c5d5ceb6fdf19ca709f80cde50e47de314  bb.tar.bz2" | sha256sum -c --quiet
rm -rf bb; mkdir bb; tar xjf bb.tar.bz2 -C bb --strip-components 1; cd bb
make allnoconfig > /dev/null
set_() { grep -q "^# CONFIG_$1 is not set" .config; sed -i "s/^# CONFIG_$1 is not set/CONFIG_$1=${2:-y}/" .config; }
for o in STATIC VI FEATURE_VI_COLON FEATURE_VI_SEARCH FEATURE_VI_YANKMARK FEATURE_VI_DOT_CMD FEATURE_VI_SET FEATURE_VI_SETOPTS FEATURE_VI_UNDO FEATURE_VI_UNDO_QUEUE LESS; do set_ $o; done
(yes "" || true) | make oldconfig > /dev/null; make -j"$(nproc)" > make.log 2>&1; cp busybox "$D/busybox"
gcc -O2 -Wall -Wextra -o "$D/dump" "$H/term.c" "$H/dump.c"
