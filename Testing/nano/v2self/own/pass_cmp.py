"""pass_cmp.py DIR OLD.bin NEW.bin SHIM_RV WORK (from the repo root): every program of DIR (pass_gen.py, pass_rnd.py) under the rules (pass_spec.lean: exhaustive
search over slot kinds, declared Buf parameters are not words), both compilers and Lean; asserts that NEW gives OLD's code wherever OLD accepts"""
import sys,glob,os,subprocess,collections
from concurrent.futures import ThreadPoolExecutor
R=os.getcwd(); SH,D=sys.argv[4],os.path.abspath(sys.argv[5]); P=sorted(glob.glob(os.path.abspath(sys.argv[1])+'/*.lean')); OLD=sys.argv[2]; NEW=sys.argv[3]
sh=lambda c,i=None,**k: subprocess.run(c,input=i,capture_output=True,**k)
spec={}
def sp(ps):
    r=sh(['lake','env','lean','--run',R+'/Testing/nano/v2self/own/pass_spec.lean']+ps,text=True,cwd=R+'/Main')
    for l in r.stdout.split('\n'):
        if ':' in l: n,x=l.split(':',1); spec[n]='parse' if 'parser' in x else 'allow' if 'ALLOW' in x else 'forbid'
with ThreadPoolExecutor(4) as e: list(e.map(sp,[P[i::4] for i in range(4)]))
def cc(b,p): return sh(['qemu-riscv64',SH,b],open(p,'rb').read()).stdout
IN=[b'\0',b'\1',b'\2']
pre=open(R+'/Nano/Main/Prelude.lean').read(); C=collections.Counter()
def one(p):
    n=os.path.basename(p); o,w=cc(OLD,p),cc(NEW,p); assert not o or o==w,('changed',p); k=(spec[n],'old+' if o else 'old-','new+' if w else 'new-'); res='-'
    if w:
        f=f'{D}/tmp_{n}.rv'; open(f,'wb').write(w); out=[sh(['qemu-riscv64',SH,f],i).stdout for i in IN]
        q=f'{D}/tmp_{n}'; open(q,'w').write(pre+'\nnamespace T\n'+open(p).read()+''.join(f'\n#eval m {list(i)}' for i in IN)+'\nend T\n')
        r=sh(['lean',q],text=True).stdout; assert 'error' not in r,(p,r)
        L=[bytes(eval(l)) for l in r.split('\n') if l.startswith('[')]; res='=Lean' if L==out else f'WRONG {p} {out} {L}'
    return k+(res,),p
bad=[]
with ThreadPoolExecutor(4) as e:
    for k,p in e.map(one,P):
        C[k]+=1
        if (k[0]=='allow')!=(k[2]=='new+') and k[0]!='parse' or 'WRONG' in k[3]: bad.append((k,p))
for k,c in sorted(C.items()): print(c,*k)
print('differences between the rules and the prototype, or wrong:',len(bad),[(k,os.path.basename(p)) for k,p in bad[:6]])
