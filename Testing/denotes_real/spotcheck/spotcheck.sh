#!/bin/bash
# Empirical Denotes spot-check: 200 `theorem t_i : a op b = c := rfl` (UInt64, ops of the prelude; c computed in Python with Lean's
# UInt64 semantics, NOT from nano runs) exported with leanexport and run through con-leche --verified: all accepted.
# Then 5 wrong variants (RHS literal patched +1 in the export): each must be rejected.
# Needs the rc3 toolchain on PATH and the con-leche exe built (`lake build con-leche:exe` in Main/). Usage: spotcheck.sh [outdir]
set -e
H=$(cd "$(dirname "$0")" && pwd); B=$H/../../../bridge/.lake/packages/con-leche/.lake/build/bin/con-leche
O=${1:-/tmp/spotcheck}; mkdir -p $O; cp $H/gen.py $O/; cd $O
python3 gen.py
lean -o S.olean S.lean
LEAN_PATH=$PWD:$(dirname $(dirname $(readlink -f $(which lean))))/lib/lean leanexport S -- $(cat names) > all.ndjson
$B --verified all.ndjson 2>&1 | grep accepted
python3 - "$B" <<'P'
import json,subprocess,sys
txt=open('all.ndjson').read()
for k,a,b,c in json.load(open('w.json')):
    pat=f'"natVal":"{c}"}}'; assert txt.count(pat)==1
    open(f'bad{k}.ndjson','w').write(txt.replace(pat,f'"natVal":"{c+1}"}}'))
    r=subprocess.run([sys.argv[1],"--verified",f'bad{k}.ndjson'],capture_output=True,text=True)
    assert r.returncode!=0; print(f"w{k}: {a}+{b}={c+1} REJECTED:",(r.stdout+r.stderr).strip().splitlines()[-1][:90])
P
