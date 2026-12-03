#!/usr/bin/env bash
# b2_nk.sh : does the compiled compiler B2 accept nk's source (ownership stage o41 included)?
# Extracts nk (NK_FILES regions, extract_nk.py), strips comments (B2's lexer takes none), runs B2 via shim_rv under
# qemu-riscv64 on the whole source, then def by def onto the accepted prefix (with a stub `m`), listing rejected defs.
# A def that only CALLS a rejected def is listed too. Needs riscv64-linux-gnu-gcc and qemu-riscv64 (apt: qemu-user).
# Prints "PASS b2 compiles nk" (status 0 on the whole source) or the rejected list; exit 1 on FAIL.
set -euo pipefail
R=$(cd "$(dirname "$0")/../../.." && pwd); cd "$R"; W=$(mktemp -d)
riscv64-linux-gnu-gcc -O2 -static Testing/nano/v2self/run/shim/shim_rv.c -o "$W/shim_rv"
python3 -I Testing/depfree/fe/extract_nk.py "$W/nk_src.lean"
python3 -I - "$W" "$R/Testing/nano/v2self/B2.bin" <<'PY'
import re,subprocess,sys
W,B2=sys.argv[1:3]
t=open(W+'/nk_src.lean').read()
t=re.sub(r'/-.*?-/','',t,flags=re.S)
t='\n'.join(l for l in t.split('\n') if not l.strip().startswith('--') and l.strip()!='')+'\n'
def run(txt):
    open(W+'/pre.lean','w').write(txt)
    r=subprocess.run(['qemu-riscv64',W+'/shim_rv',B2],stdin=open(W+'/pre.lean','rb'),capture_output=True)
    return 'status 0' in r.stderr.decode()
if run(t): print('PASS b2 compiles nk (status 0)'); sys.exit(0)
bl=[];cur=[]
for l in t.split('\n'):
    if l.startswith('def ') and cur: bl.append(cur);cur=[]
    if l: cur.append(l)
bl.append(cur)
names=[re.match(r'def (\w+)',b[0]).group(1) for b in bl]
M='def m (x : List UInt8) : List UInt8 := put [] 0'
good=[];bad=[]
for k in range(len(bl)-1):
    (good if run('\n'.join(sum([bl[j] for j in good]+[bl[k]],[]))+'\n'+M+'\n') else bad).append(k)
print('FAIL b2 rejects nk; rejected defs (direct or via a call):',' '.join(names[k] for k in bad)); sys.exit(1)
PY
