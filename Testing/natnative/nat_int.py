"""NAT_NATIVE: as nat_u64.py, over Int + Nat + UInt64 (I = Int, W = UInt64). R = the local rule of the note.
T = simple inference; L = Lean's verdict and value. Also a local rule R for the numbers that end up UInt64."""
import random, re, subprocess, sys, os
from concurrent.futures import ThreadPoolExecutor
B=1<<64
class Bad(Exception): pass
class Skip(Exception): pass
# ---- terms: ('n',k) ('v',x) ('b',op,a,b) ('if',c,a,b,t,e) ('let',x,v,b) ('lt2',x,y,v1,v2,b) ('m',d,k,t,x,e) ('call',f,args)
SIG={'hu':(('I','N'),'I'),'hn':(('N','I'),'N')}
class G:
    def __init__(s,r,ops): s.r=r; s.i=0; s.ops=ops
    def fresh(s): s.i+=1; return f'x{s.i}'
    def atom(s,sc):
        r=s.r
        return ('n',r.choice([0,1,2,3,5,7])) if r.random()<.42 else ('v',r.choice(sc))
    def e(s,d,sc):
        r=s.r; p=r.random()
        if d<=0 or p<.18: return s.atom(sc)
        if p<.52: return ('b',r.choice(s.ops),s.e(d-1,sc),s.e(d-1,sc))
        if p<.64: return ('if',r.choice(['<','==']),s.e(d-2,sc),s.e(d-2,sc),s.e(d-1,sc),s.e(d-1,sc))
        if p<.82: x=s.fresh(); return ('let',x,s.e(d-1,sc),s.e(d-1,sc+[x,x]))
        if p<.88: x,y=s.fresh(),s.fresh(); return ('lt2',x,y,s.e(d-2,sc),s.e(d-2,sc),s.e(d-1,sc+[x,y]))
        if p<.95: x=s.fresh(); return ('m',s.e(d-2,sc),r.choice([0,1,2]),s.e(d-1,sc),x,s.e(d-1,sc+[x]))
        f=r.choice(list(SIG)); return ('call',f,[s.atom(sc) for _ in SIG[f][0]])
def show(t):
    k=t[0]
    if k=='n': return str(t[1])
    if k=='v': return t[1]
    if k=='b': return f'({show(t[2])} {t[1]} {show(t[3])})'
    if k=='if': return f'(if {show(t[2])} {t[1]} {show(t[3])} then {show(t[4])} else {show(t[5])})'
    if k=='let': return f'(let {t[1]} := {show(t[2])}; {show(t[3])})'
    if k=='lt2': return f'(let ({t[1]}, {t[2]}) := ({show(t[3])}, {show(t[4])}); {show(t[5])})'
    if k=='m': return f'(match {show(t[1])} with | {t[2]} => {show(t[3])} | {t[4]} => {show(t[5])})'
    return f'({t[1]} {" ".join(show(a) for a in t[2])})'
class Inf:
    def __init__(s): s.p={}; s.c=0; s.at={}
    def new(s): s.c+=1; return s.c
    def f(s,a):
        while a in s.p: a=s.p[a]
        return a
    def u(s,a,b):
        a,b=s.f(a),s.f(b)
        if a==b: return
        if isinstance(a,int): s.p[a]=b
        elif isinstance(b,int): s.p[b]=a
        else: raise Bad
    def t(s,t,en):
        k=t[0]
        if k=='n': y=s.new()
        elif k=='v': y=en[t[1]]
        elif k=='b':
            y=s.t(t[2],en); s.u(y,s.t(t[3],en))
        elif k=='if': s.u(s.t(t[2],en),s.t(t[3],en)); y=s.t(t[4],en); s.u(y,s.t(t[5],en))
        elif k=='let': y=s.t(t[3],{**en,t[1]:s.t(t[2],en)})
        elif k=='lt2': y=s.t(t[5],{**en,t[1]:s.t(t[3],en),t[2]:s.t(t[4],en)})
        elif k=='m': d=s.t(t[1],en); y=s.t(t[3],en); s.u(y,s.t(t[5],{**en,t[4]:d}))
        else:
            ps,y=SIG[t[1]]
            for a,q in zip(t[2],ps): s.u(s.t(a,en),q)
        s.at[id(t)]=y; return y
    def ty(s,t):
        a=s.f(s.at[id(t)]); return 'N' if isinstance(a,int) else a
def ev(I,t,en):
    k=t[0]
    if k=='n': return t[1]
    if k=='v': return en[t[1]]
    if k=='b':
        a,b=ev(I,t[2],en),ev(I,t[3],en); y=I.ty(t); U=y=='W'; o=t[1]
        if o=='+': z=a+b
        elif o=='-': z=max(a-b,0) if y=='N' else a-b
        elif o=='*': z=a*b
        elif o in '/%':
            q=0 if b==0 else (a//b if b>0 else -(a//-b)); z=q if o=='/' else a-b*q
        else:
            if y=='I': raise Skip
            if U: b%=64
            if b>300 or a.bit_length()>4000: raise Skip
            z=a<<b if o=='<<<' else a>>b
        return z%B if U else z
    if k=='if':
        a,b=ev(I,t[2],en),ev(I,t[3],en); return ev(I,t[4] if (a<b if t[1]=='<' else a==b) else t[5],en)
    if k=='let': return ev(I,t[3],{**en,t[1]:ev(I,t[2],en)})
    if k=='lt2': return ev(I,t[5],{**en,t[1]:ev(I,t[3],en),t[2]:ev(I,t[4],en)})
    if k=='m':
        d=ev(I,t[1],en); return ev(I,t[3],en) if d==t[2] else ev(I,t[5],{**en,t[4]:d})
    a=[ev(I,x,en) for x in t[2]]; return a[0] if t[1]=='hu' else a[0]+1
# ---- the local rule R: a number that ends up UInt64 needs, in its operator tree or comparison, an operand whose type is
# already known, and no shift, let or match anywhere to its right there; or it stands where the type is known
SH=('<<<','>>>')
def evt(t):
    if t[0] in('let','lt2','m') or (t[0]=='b' and t[1] in SH): return True
    return any(evt(z) for x in t[1:] for z in ([x] if isinstance(x,tuple) else x if isinstance(x,list) else []))
def num(t): return t[0]=='n' or (t[0]=='b' and t[1] not in SH and num(t[2]) and num(t[3])) or (t[0]=='if' and num(t[4]) and num(t[5]))
def tree(x): return tree(x[2])+tree(x[3]) if x[0]=='b' and x[1] not in SH else [x]
def inner(I,t,en):
    if t[0]=='b': return inner(I,t[2],en) and inner(I,t[3],en)
    if t[0]=='if': return group(I,tree(t[2])+tree(t[3]),en)[0] and inner(I,t[4],en) and inner(I,t[5],en)
    return True
def group(I,ls,en):
    if I.ty(ls[0])=='N': return all(inner(I,x,en) if num(x) else R(I,x,False,en)[0] for x in ls),True
    rs=[(inner(I,x,en),False) if num(x) else R(I,x,False,en) for x in ls]
    anchor=any(r[1] for r in rs); has=any(num(x) for x in ls)
    late=any(num(x) and any(evt(y) for y in ls[j+1:]) for j,x in enumerate(ls))
    return all(r[0] for r in rs) and all(num(x) or r[1] for x,r in zip(ls,rs)) and (not has or (anchor and not late)),anchor
def R(I,t,exp,en):
    """(ok, the type is known without looking further)"""
    k=t[0]; N=I.ty(t)=='N'
    if k=='n': return exp or N,N
    if k=='v': return exp or en[t[1]],en[t[1]]
    if k=='b' and t[1] in SH:
        o1,s1=R(I,t[2],False,en); o2,s2=(inner(I,t[3],en),True) if num(t[3]) else R(I,t[3],False,en); return o1 and s1 and o2 and s2,s1
    if k=='b': return group(I,tree(t),en)
    if k=='if':
        oc=group(I,tree(t[2])+tree(t[3]),en)[0]; o1,s1=R(I,t[4],exp,en); o2,s2=R(I,t[5],exp,en); return oc and o1 and o2 and (exp or N or (s1 and s2)),N or (s1 and s2)
    if k=='let':
        o,s=R(I,t[2],False,en); return o and s and R(I,t[3],exp,{**en,t[1]:s})[0],N
    if k=='lt2':
        o,s=R(I,t[3],False,en); o1,s1=R(I,t[4],False,en); return o and o1 and s and s1 and R(I,t[5],exp,{**en,t[1]:s,t[2]:s1})[0],N
    if k=='m':
        o,s=R(I,t[1],False,en); return o and s and R(I,t[3],exp,en)[0] and R(I,t[5],exp,{**en,t[4]:s})[0],N
    return all(R(I,a,True,en)[0] for a in t[2]),True
VALS=[(0,0),(1,3),(-7,1),(-100,5),(13,2)]
def batch(seed,n,ops,depth):
    out=[]; r=random.Random(seed); defs=[]
    for i in range(n):
        g=G(r,ops); t=g.e(depth,['a','b','n','a','c','a']); res=r.choice('IIN')
        I=Inf(); 
        try: I.u(I.t(t,{'a':'I','b':'I','n':'N','c':'W'}),res); ok=True
        except Bad: ok=False
        defs.append((t,res,ok,I))
    f=f'b{seed}.lean'; pre='set_option linter.all false\ndef hu (a : Int) (n : Nat) : Int := a\ndef hn (n : Nat) (a : Int) : Nat := n + 1\n'
    L=[f'def g{i} (a b : Int) (n : Nat) (c : UInt64) : {"Int" if d[1]=="I" else "Nat"} := {show(d[0])}' for i,d in enumerate(defs)]
    open(f,'w').write(pre+'\n'.join(L)+'\n')
    o=subprocess.run(['lean',f],capture_output=True,text=True).stdout
    assert o.count("error")<100
    rej={int(x)-4 for x in re.findall(rf'{f}:(\d+):\d+: error',o)}
    assert all(0<=x<n for x in rej),o[:500]
    want={}; ev_=[]
    for i,(t,res,ok,I) in enumerate(defs):
        if ok and i not in rej:
            try:
                want[i]=[ev(I,t,{'a':a,'b':a//3+1,'n':m,'c':m+4}) for a,m in VALS]
                ev_.append(f'#eval IO.println s!"V {i} {{[{", ".join(f"g{i} ({a}) ({a//3+1}) {m} {m+4}" for a,m in VALS)}]}}"')
            except Skip: pass
    open(f,'w').write(pre+'\n'.join(L[i] if i not in rej else '' for i in range(n))+'\n'+'\n'.join(ev_)+'\n')
    p=subprocess.run(['lean',f],capture_output=True,text=True); assert p.returncode==0,p.stdout[:800]
    got={int(i):eval(v) for i,v in re.findall(r'^V (\d+) (.*)$',p.stdout,re.M)}; assert set(got)==set(want); os.remove(f)
    for i,(t,res,ok,I) in enumerate(defs):
        l=i not in rej; rr=ok and R(I,t,True,{'a':True,'b':True,'n':True,'c':True})[0]
        out.append((ok,l,rr,got.get(i)==want.get(i) if i in want else None,any(I.ty(x)!='N' for x in nums(t)) if ok else None,L[i]))
    return out
def nums(t):
    if t[0]=='n': return [t]
    return [y for x in t[1:] for z in ([x] if isinstance(x,tuple) else x if isinstance(x,list) else []) for y in nums(z)]
if __name__=='__main__':
    s0,nb,depth=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); ops=['+','-','*','/','%','<<<','>>>']
    with ThreadPoolExecutor(4) as p: res=[x for b in p.map(lambda s:batch(s,45,ops,depth),range(s0,s0+nb)) for x in b]
    c=lambda f:sum(1 for x in res if f(x))
    print('defs',len(res),'| Lean accepts',c(lambda x:x[1]),'| inference accepts',c(lambda x:x[0]))
    print('Lean accepts, inference refuses:',c(lambda x:x[1] and not x[0]))
    print('both: value compared',c(lambda x:x[3] is not None),'WRONG VALUE',c(lambda x:x[3] is False),'of these passed by the rule',c(lambda x:x[3] is False and x[2]))
    print('inference accepts, Lean rejects:',c(lambda x:x[0] and not x[1]),'of these with no UInt64 number:',c(lambda x:x[0] and not x[1] and not x[4]))
    print('local rule accepts',c(lambda x:x[2]),'| Lean rejects those:',c(lambda x:x[2] and not x[1]),'| valid programs it loses:',c(lambda x:x[1] and x[0] and not x[2]))
    for nm,f in [('WRONGR',lambda x:x[3] is False and x[2]),('WRONG',lambda x:x[3] is False),('LEANONLY',lambda x:x[1] and not x[0]),('NO-U',lambda x:x[0] and not x[1] and not x[4]),('R-VIOL',lambda x:x[2] and not x[1])]:
        for x in sorted([x for x in res if f(x)],key=lambda x:len(x[5]))[:6]: print(nm,x[5])
