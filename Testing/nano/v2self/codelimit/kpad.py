#!/usr/bin/env python3
"""kpad.py WORK VARIANT...: native x86-64 ns of each kernel's longest case (base's RISC-V instructions), as the mean over 16 code positions (0, 4, ..., 60 bytes past a page
start; ktime.c's PAD), so that code alignment does not count as a change; per position the best
of SERIES (3) rounds over all positions, the variants in turn, so that a slow moment of the machine does not count either.  ± = half the spread of base over the positions.  Run ktime.py first
(it builds WORK/ktime and checks the outputs), on an idle machine; one process at a time."""
import sys,re,os,glob,subprocess,tempfile
from math import prod
D=os.path.dirname(os.path.abspath(__file__)); R=D+'/../../../..'; W=sys.argv[1]; VS=['base']+sys.argv[2:]; T=tempfile.mkdtemp()
C=re.compile(r'^-- case \(hex\): ([0-9a-f ]*)-> ([0-9a-f ]*)$',re.M); LIB=open(R+'/Nano/Lib/Math.lean').read()
def x(code,inp): r=subprocess.run([W+'/shim_x86',code],input=inp,capture_output=True); assert r.returncode==0,r.stderr; return r.stdout
def instr(i):
    open(T+'/in','wb').write(i); e=subprocess.run([W+'/nanorun_b',T+'/rv',T+'/in',T+'/out',str(64<<20)],capture_output=True,text=True).stderr
    return int(re.search(r'(\d+) instructions',e).group(1))
q={v:[] for v in VS}
for f in sorted(glob.glob(R+'/Testing/programs/kernels/*.lean')):
    t=open(f).read(); src=((LIB if re.search(r'^-- lib: math$',t,re.M) else '')+t).encode(); n=os.path.basename(f)[:-5]
    open(T+'/rv','wb').write(x(W+'/base/S.x86',src)); a,b=max(((bytes.fromhex(a),bytes.fromhex(b)) for a,b in C.findall(t)),key=lambda c:instr(c[0]))
    open(T+'/in','wb').write(a); m={v:[1e18]*16 for v in VS}
    for v in VS:
        open(T+'/'+v,'wb').write(x(f'{W}/{v}/JX.x86',x(f'{W}/{v}/S.x86',src))); assert x(T+'/'+v,a)==b,(n,v)
    for _ in range(int(os.environ.get('SERIES','3'))):
        for j in range(16):
            for v in VS: m[v][j]=min(m[v][j],float(subprocess.run([W+'/ktime',T+'/'+v,T+'/in',str(4*j)],capture_output=True,text=True,check=True).stdout))
    M={v:sum(m[v])/16 for v in VS}; sp=(max(m['base'])-min(m['base']))/M['base']*50
    for v in VS: q[v].append(M[v]/M['base'])
    print(n,f"{M['base']:.0f} ±{sp:.0f}%",*[f"{M[v]:.0f} ({100*M[v]/M['base']-100:+.1f}%)" for v in VS[1:]],sep=' | ',flush=True)
for v in VS[1:]: print(f'{v}: geomean {prod(q[v])**(1/len(q[v])):.3f}, worst {max(q[v]):.3f}')
