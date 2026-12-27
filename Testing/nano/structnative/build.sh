#!/bin/bash
# OUT=/work/folder build.sh [GITREF]: the prototype as a native binary $OUT/flat, on the spec files of GITREF
# (default HEAD, with the working tree's Typ*.lean), and $OUT/nanorun.  lean, leanc, gcc on PATH.
set -e
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/../../.." && pwd); REF=${1:-HEAD}
mkdir -p $OUT/src $OUT/ol $OUT/c; git -C $ROOT archive $REF Nano | tar -x -C $OUT/src
cp $ROOT/Nano/Lexer/Typ.lean $ROOT/Nano/Lexer/TypSpec.lean $OUT/src/Nano/Lexer/
cp $HERE/StructSpec.lean $HERE/Flat.lean $OUT/src/; cd $OUT/src; export LEAN_PATH=$OUT/ol
order() { python3 - "$1" <<'P'
import re,sys,os
seen=[]
def go(m):
    p=m.replace('.','/')+'.lean'
    if m in seen or not os.path.exists(p): return
    for l in open(p):
        r=re.match(r'import (\S+)',l)
        if r: go(r.group(1))
    seen.append(m)
go(sys.argv[1]); print(*seen)
P
}
rm -f $OUT/c/*.o
for m in $(order Flat); do p=${m//.//}; mkdir -p $OUT/ol/$(dirname $p); lean -R . -o $OUT/ol/$p.olean -c $OUT/c/$m.c $p.lean; done
ls $OUT/c/*.c | xargs -P4 -I{} leanc -c -O2 -o {}.o {}
leanc -o $OUT/flat $OUT/c/*.o; gcc -O2 -o $OUT/nanorun $ROOT/Testing/nano/v2self/run/nanorun.c
