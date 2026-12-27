#!/bin/bash
# OUT=/work/folder build.sh: $OUT/flat (Flat.lean as a native binary, from the working tree) and $OUT/nanorun.
# lean, leanc, gcc on PATH.
set -e
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/../../.." && pwd)
rm -rf $OUT/src; mkdir -p $OUT/src $OUT/ol $OUT/c; cp -r $ROOT/Nano $HERE/Flat.lean $OUT/src/; cd $OUT/src; export LEAN_PATH=$OUT/ol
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
rm -f $OUT/c/*
for m in $(order Flat); do p=${m//.//}; mkdir -p $OUT/ol/$(dirname $p); lean -R . -o $OUT/ol/$p.olean -c $OUT/c/$m.c $p.lean; done
ls $OUT/c/*.c | xargs -P4 -I{} leanc -c -O2 -o {}.o {}
leanc -o $OUT/flat $OUT/c/*.o; gcc -O2 -o $OUT/nanorun $ROOT/Testing/nano/v2self/run/nanorun.c
