from classify import *
import subprocess,sys
def clo(C,n):
    s=set();st=[n]
    while st:
        x=st.pop()
        if x in s: continue
        s.add(x); st+=C[x]
    return s
_c={}
def srcfile(root,m):
    if m not in _c: _c[m]=open(subprocess.run(['find',root,'-path','*/'+m.replace('.','/')+'.lean','-not','-path','*/.lake/*'],capture_output=True,text=True).stdout.split('\n')[0]).read().split('\n')
    return _c[m]
def strip(t):
    t=re.sub(r'/-.*?-/','',t,flags=re.S); t=re.sub(r'--.*','',t); return '\n'.join(l for l in t.split('\n') if l.strip())
def info(P,root,n):
    R,U,B,C,TT=P; s=clo(C,n); f=set().union(*(B[x] for x in s))
    ls=sum(U[x]['e']-U[x]['l']+1 for x in s); tx=sum(len(strip('\n'.join(srcfile(root,U[x]['m'])[U[x]['l']-1:U[x]['e']]))) for x in s)
    return len(s),ls,tx,sum(U[x]['size'] for x in s),max(U[x]['binders'] for x in s),sorted(f),s
if __name__=='__main__':
    for nm,root in(('svg','src/lean-svg'),('align','src/lean-align')):
        P=project(nm); R,U,B,C,TT=P
        I={n:(clo(C,n)) for n in U}; F={n:frozenset().union(*(B[x] for x in I[n])) for n in U}
        for k in(0,1,2,3,4):
            l=sorted((n for n in U if len(F[n])==k),key=lambda n:-len(I[n]))[:14]
            print(nm,k); 
            for n in l: print('   ',U[n]['u'],U[n]['m'],U[n]['l'],len(I[n]),sorted(F[n]))
        for q in sys.argv[1:]:
            for n in U:
                if U[n]['u']==q: print(q,U[n]['m'],U[n]['l'],*info(P,root,n)[:6])
        print('whole',nm,'text of the defs without comments',sum(len(strip('\n'.join(srcfile(root,U[x]['m'])[U[x]['l']-1:U[x]['e']]))) for x in U),'types',len(TT),'fields max',sorted(((t['nf'],k) for k,t in TT.items()),reverse=True)[:6])
