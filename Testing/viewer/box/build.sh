#!/usr/bin/env bash
# box/build.sh OUT -- the viewer for LeanBox: one raw file, the DVI fonts inside.
# MUSL: the built musl tree; LEANBOX: a checkout of keep_round1_musl (GPL-2.0:
# its leanbox-cc, library table and start code are linked, so the RESULT is
# under that licence; none of its files are here).
# With OUT ending in .linux: the same sources with musl-gcc, for measuring.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d); trap 'rm -r "$tmp"' EXIT
python3 "$here/box/fonts.py" "$tmp/box_fonts.h"
flags=(-O2 -DVIEW_BOX -I"$tmp" -ffunction-sections -fdata-sections)
case $1 in
  *.linux) musl-gcc -static "${flags[@]}" -Wl,--gc-sections -s "$here"/src/*.c -o "$1" -lm;;
  *) MUSL=${MUSL:?} GUEST=${LEANBOX:?}/guest "$LEANBOX/libc/leanbox-cc" --memfiles "${flags[@]}" "$here"/src/*.c -o "$1";;
esac
ls -l "$1" | awk '{print $5 " bytes"}'
