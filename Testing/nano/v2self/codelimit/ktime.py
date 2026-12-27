#!/usr/bin/env python3
"""ktime.py WORK VARIANT...: Testing/programs/kernels compiled by WORK/base and by prototypes (proto2.sh): RISC-V instructions, and ns per call of
the x86-64 code in one process (ktime.c, best of 9 batches), summed over the kernel's cases.  Run memcheck.py first (it builds nanorun_b)."""
import sys,re,os,glob,subprocess,tempfile
D=os.path.dirname(os.path.abspath(__file__)); R=D+'/../../../..'; W=sys.argv[1]; VS=['base']+sys.argv[2:]; T=tempfile.mkdtemp()
subprocess.run(['cc','-O2',D+'/ktime.c','-o',W+'/ktime'],check=True)
C=re.compile(r'^-- case \(hex\): ([0-9a-f ]*)-> ([0-9a-f ]*)$',re.M); LIB=open(R+'/Nano/Lib/Math.lean').read()
def x(code,inp): r=subprocess.run([W+'/shim_x86',code],input=inp,capture_output=True); assert r.returncode==0,r.stderr; return r.stdout
print('kernel',*[f'{v}: instr ns' for v in VS],sep=' | '); worst={v:[] for v in VS}
for f in sorted(glob.glob(R+'/Testing/programs/kernels/*.lean')):
    t=open(f).read(); src=((LIB if re.search(r'^-- lib: math$',t,re.M) else '')+t).encode(); cs=[(bytes.fromhex(a),bytes.fromhex(b)) for a,b in C.findall(t)]; row=[]
    for v in VS:
        rv=x(f'{W}/{v}/S.x86',src); open(T+'/rv','wb').write(rv); open(T+'/x','wb').write(x(f'{W}/{v}/JX.x86',rv)); I=N=0
        for a,b in cs:
            open(T+'/in','wb').write(a); open(T+'/out','wb').write(b'')
            e=subprocess.run([W+'/nanorun_b',T+'/rv',T+'/in',T+'/out',str(64<<20)],capture_output=True,text=True).stderr
            assert open(T+'/out','rb').read()==b,(f,v,e); I+=int(re.search(r'(\d+) instructions',e).group(1))
            N+=float(subprocess.run([W+'/ktime',T+'/x',T+'/in'],capture_output=True,text=True,check=True).stdout)
        row.append((I,N))
    for v,(i,n) in zip(VS,row): worst[v].append((n/row[0][1],i/row[0][0],os.path.basename(f)[:-5]))
    print(os.path.basename(f)[:-5],*[f'{i} {n:.0f}'+('' if k==0 else f' ({100*i/row[0][0]-100:+.0f}% {100*n/row[0][1]-100:+.0f}%)') for k,(i,n) in enumerate(row)],sep=' | ')
from math import prod
for v in VS[1:]:
    w=worst[v]; print(v,'geomean time %.3f instr %.3f'%(prod(a for a,_,_ in w)**(1/len(w)),prod(b for _,b,_ in w)**(1/len(w))),'worst',[(k,round(a,2)) for a,_,k in sorted(w,reverse=True)[:6]])
