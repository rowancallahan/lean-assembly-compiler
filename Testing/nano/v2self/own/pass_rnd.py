"""random well-typed programs over Buf / UInt64: small defs that return, pass on, pair, push, measure buffers, variables reused at random (so aliasing is common)"""
import random,sys,os
D,seed,N=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); os.makedirs(D,exist_ok=True)
RT={'B':'Buf','W':'UInt64','BW':'Buf × UInt64','WB':'UInt64 × Buf','BB':'Buf × Buf'}
def gen(r):
    defs=[]; 
    def pick(env,t): c=[n for n,k in env if k==t]; return r.choice(c) if c else None
    def ex(t,env,d):
        if t=='W':
            o=r.random(); v=pick(env,'W'); 
            if d>0 and o<.35: return f'(bsize {ex("B",env,d-1)})'
            if d>0 and o<.45: return f'(bget {ex("B",env,d-1)} 0)'
            if d>0 and o<.6: return f'({ex("W",env,d-1)} + {ex("W",env,d-1)})'
            c=[f for f in defs if f[2]=='W']
            if d>0 and o<.7 and c: return call(r.choice(c),env,d)
            return v if v and r.random()<.8 else f'(u64 {r.randint(0,9)})'.replace('u64 ','')  .strip('()') if False else (v or None) or call0(env)
        o=r.random(); v=pick(env,'B')
        c=[f for f in defs if f[2]=='B']
        if d>0 and o<.4 and c: return call(r.choice(c),env,d)
        if d>0 and o<.6: return f'(bpush {ex("B",env,d-1)} {ex("W",env,d-1)})'
        return v if v and r.random()<.9 else 'bnew'
    def call0(env): return '(bsize bnew)'
    def call(f,env,d): return '('+f[0]+''.join(' '+a for a in ([str(r.randint(0,3))] if f[3] else [])+[ex(t,env,d-1) for t in f[1]])+')'
    def res(t,env,d): return '('+', '.join(ex(c,env,d) for c in t)+')' if len(t)==2 else ex(t,env,d)
    def body(t,env,d,ind='  '):
        o=r.random(); s=''
        for k in range(r.choice([0,0,0,1])):
            n='pqs'[k]; tt=r.choice('BBW'); s+=f'{ind}let {n} := {ex(tt,env,d)};\n'; env=[e for e in env if e[0]!=n]+[(n,tt)]
        if o<.35: return s+f'{ind}if {ex("W",env,1)} == {r.randint(0,2)} then {res(t,env,d)} else {res(t,env,d)}\n'
        return s+f'{ind}{res(t,env,d)}\n'
    out=''
    for i in range(r.randint(1,3)):
        ps=r.choice(['B','B','BW','WB','BB','BBW']); t=r.choice(['B','B','B','W','BW','WB','BB']); lp=r.random()<.3; nm=f'f{i}'; vs=[('bcu'[j],k) for j,k in enumerate(ps)]
        if lp:
            out+=f'def {nm} : Nat → '+''.join(RT[k]+' → ' for k in ps)+RT[t]+'\n  | 0, '+', '.join(v for v,_ in vs)+' => '+res(t,vs,r.randint(0,1))+'\n  | n + 1, '+', '.join(v for v,_ in vs)+f' => {nm} n '+' '.join(ex(k,vs,r.randint(0,1)) for k in ps)+'\n'
        else: out+=f'def {nm} '+' '.join(f'({v} : {RT[k]})' for v,k in vs)+f' : {RT[t]} :=\n'+body(t,vs,r.randint(0,2))
        defs.append((nm,ps,t,lp))
    f=defs[-1]; env=[('w','W'),('b','B')]
    out+='def m (x : List UInt8) : List UInt8 :=\n  let w := rd x 0;\n  let b := bpush bnew w;\n'
    a=call(f,env,2)[1:-1]
    if len(f[2])==2:
        out+=f'  let (y, z) := {a};\n'; e=[f'(bsize {n})' if k=='B' else n for n,k in zip('yz',f[2])]
        if r.random()<.5 and 'B' in f[2]:
            n='yz'[f[2].index('B')]; out+=f'  let q := bpush {n} 3;\n'; e.append('(bsize q)')
    else:
        out+=f'  let y := {a};\n'; e=['(bsize y)','(bget y 0)'] if f[2]=='B' else ['y']
    if r.random()<.2: e.append('(bsize b)')
    s='[]'
    for z in e: s=f'(put {s} {z})'
    return out+'  '+s[1:-1]+'\n'
for i in range(N): open(f'{D}/r{i:04}.lean','w').write(gen(random.Random(seed*100000+i)))
