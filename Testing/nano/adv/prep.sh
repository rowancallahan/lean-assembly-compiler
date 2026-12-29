#!/bin/sh
# prep.sh [B2.bin ..]: build what adv.py needs, in this folder. Without arguments: this checkout's compiler, as cur.x86.
set -eu; cd "$(dirname "$0")"; V=../v2self
cc -O2 $V/run/nanorun.c -o nanorun; cc -O2 $V/run/shim/shim_x86.c -o shim; cc -O2 many.c -o many
(cd $V/native_x86 && python3 build_jx86.py > /dev/null); [ $# -gt 0 ] || { cp $V/B2.bin cur.bin; set -- cur.bin; }
./nanorun "$1" $V/native_x86/jx86_input.txt jx.bin 1024
./nanorun jx.bin jx.bin jxself.x86 1024   # for cm.py
for b in "$@"; do ./nanorun jx.bin "$b" "$(basename "$b" .bin).x86" 1024; test -s "$(basename "$b" .bin).x86"; done
lean -o Pre.olean Pre.lean; mkdir -p w
