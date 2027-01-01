#!/usr/bin/env python3
"""pass.py DIR [SEED N]: buffers passed through defs, ifs, pairs and loops (Testing/notes/OWN_PASS.md); run from the repo root.
DIR has B2.bin, shim_rv, and optionally GA_arm.bin + shim_arm, N_x86.bin + shim_x86.
 1. must accept: every program of P without X_, output = Lean's #eval on every target;  must refuse: X_* and fuzz/alias/same_*.lean (aliasing)
 2. N random typed programs, variables reused at random: an accepted one gives Lean's output on every target; one that the RULES forbid
    (pass_spec.lean: exhaustive search over slot kinds with OwnSpec.progOk) and that calls all its defs is refused; one that the rules allow is accepted, unless another stage refuses it; at least a tenth is accepted
 3. chains of defs that only pass a buffer on: 200 accepted, 1,100 refused cleanly (the stage makes at most 1,000 runs)
 4. self-test: a compiler whose final check is skipped (o41) must be caught by 1 and by 2.
UNPROVEN test glue; every failure stops with an assertion."""
import sys,os,re,random,subprocess,collections
from concurrent.futures import ThreadPoolExecutor
D=os.path.abspath(sys.argv[1]); SEED=int(sys.argv[2]) if len(sys.argv)>2 else 20261227; N=int(sys.argv[3]) if len(sys.argv)>3 else 200
R=os.getcwd(); V='Testing/nano/v2self'; IN=[b'',b'\0',b'\1\2',b'\2ab']; PRE=open('Nano/Main/Prelude.lean').read()
def sh(c,i=None,**k):   # the compiler without its final check accepts what nano refuses: not to be recorded as accepted (run/accepted.h)
    if str(c[-1]).endswith('B2_nocheck.bin'): k['env']={x:y for x,y in os.environ.items() if x!='NANO_ACCEPTED'}
    return subprocess.run(c,input=i,capture_output=True,**k)
RV=['qemu-riscv64',D+'/shim_rv']; TG={'rv':(RV,'B2.bin'),'arm':(['qemu-aarch64',D+'/shim_arm'],'GA_arm.bin'),'x86':([D+'/shim_x86'],'N_x86.bin')}
TG={k:(s,D+'/'+b) for k,(s,b) in TG.items() if os.path.exists(D+'/'+b)}; assert 'rv' in TG
def cc(run,comp,s): return sh(run+[comp],s.encode()).stdout
def outs(run,code,n):
    f=f'{D}/{n}.bin'; open(f,'wb').write(code); return [sh(run+[f],i).stdout for i in IN]
def lean(s,n):
    f=f'{D}/{n}.lean'; open(f,'w').write(PRE+'\nnamespace T\n'+s+''.join(f'\n#eval m {list(i)}' for i in IN)+'\nend T\n'); t=sh(['lean',f],text=True).stdout
    assert 'error' not in t,(n,t); L=[bytes(eval(l)) for l in t.split('\n') if l.startswith('[')]; assert len(L)==len(IN),(n,t); return L
# ---- 1. fixed programs
M='def m (x : List UInt8) : List UInt8 :=\n'
P={}
def a(n,s): assert n not in P; P[n]=s
# --- should be accepted (ordinary)
a('id_new','def f (b : Buf) : Buf := b\n'+M+'  put [] (bsize (f (bpush bnew 5)))\n')
a('id_bnew','def f (b : Buf) : Buf := b\n'+M+'  put [] (bsize (f bnew))\n')
a('id_let','def f (b : Buf) : Buf := b\n'+M+'  let b := bpush bnew 7;\n  let c := f b;\n  put [] (bget c 0)\n')
a('id_push','def f (b : Buf) : Buf := b\n'+M+'  let c := bpush (f (bpush bnew 3)) 4;\n  put (put [] (bsize c)) (bget c 0)\n')
a('id_chain','def f (b : Buf) : Buf := b\ndef g (b : Buf) : Buf := f b\ndef h (b : Buf) : Buf := g b\n'+M+'  put [] (bget (h (bpush bnew 9)) 0)\n')
a('if_both','def f (b : Buf) (c : Buf) (n : UInt64) : Buf := if n == 0 then b else c\n'+M+'  put [] (bsize (f (bpush bnew 1) bnew (rd x 0)))\n')
a('if_one','def f (b : Buf) (n : UInt64) : Buf := if n == 0 then b else bnew\n'+M+'  put [] (bsize (f (bpush bnew 1) (rd x 0)))\n')
a('if_push','def f (b : Buf) (n : UInt64) : Buf := if n == 0 then b else bpush b n\n'+M+'  put [] (bsize (f (bpush bnew 1) (rd x 0)))\n')
a('pair_id','def f (b : Buf) (n : UInt64) : Buf × UInt64 := (b, n)\n'+M+'  let (b, n) := f (bpush bnew 1) (rd x 0);\n  put (put [] (bsize b)) n\n')
a('pair_inc','def f (b : Buf) (n : UInt64) : Buf × UInt64 := (b, n + 1)\n'+M+'  let (b, n) := f (bpush bnew 1) (rd x 0);\n  put (put [] (bsize b)) n\n')
a('pair_size','def f (b : Buf) : Buf × UInt64 := (b, bsize b)\n'+M+'  let (b, n) := f (bpush bnew 1);\n  put (put [] (bget b 0)) n\n')
a('pair_size2','def f (b : Buf) : UInt64 × Buf := (bsize b, b)\n'+M+'  let (n, b) := f (bpush bnew 1);\n  put (put [] (bget b 0)) n\n')
a('swap','def f (b : Buf) (c : Buf) : Buf × Buf := (c, b)\n'+M+'  let (b, c) := f (bpush bnew 1) bnew;\n  put (put [] (bsize b)) (bsize c)\n')
a('pick','def f (b : Buf) (c : Buf) : Buf := b\n'+M+'  put [] (bsize (f (bpush bnew 1) bnew))\n')
a('loop_id','def f : Nat → Buf → Buf\n  | 0, b => b\n  | n + 1, b => f n b\n'+M+'  put [] (bsize (f 3 (bpush bnew 1)))\n')
a('loop_cnt','def f : Nat → Buf → UInt64 → Buf × UInt64\n  | 0, b, k => (b, k)\n  | n + 1, b, k => f n b (k + 1)\n'+M+'  let (b, k) := f 3 (bpush bnew 1) (rd x 0);\n  put (put [] (bsize b)) k\n')
a('loop_exit','def f : Nat → Buf → UInt64 → Buf\n  | 0, b, k => b\n  | n + 1, b, k => if k == 0 then b else f n b (k - 1)\n'+M+'  put [] (bsize (f 300 (bpush bnew 1) (rd x 0)))\n')
a('loop_push','def f : Nat → Buf → UInt64 → Buf\n  | 0, b, k => b\n  | n + 1, b, k => f n (bpush b k) (k + 1)\n'+M+'  put [] (bsize (f 5 bnew (rd x 0)))\n')
a('loop_call_id','def f (b : Buf) : Buf := b\ndef g : Nat → Buf → Buf\n  | 0, b => b\n  | n + 1, b => g n (f b)\n'+M+'  put [] (bsize (g 5 (bpush bnew 2)))\n')
a('loop_call_id_push','def f (b : Buf) : Buf := b\ndef g : Nat → Buf → Buf\n  | 0, b => b\n  | n + 1, b => g n (bpush (f b) 1)\n'+M+'  put [] (bsize (g 5 (bpush bnew 2)))\n')
a('let_id','def f (b : Buf) : Buf :=\n  let c := b;\n  c\n'+M+'  put [] (bsize (f (bpush bnew 1)))\n')
# refused by the parser (a lone first `List UInt8` is the input), not by ownership: `def f (o : List UInt8) := o`
a('out_if','def f (x : List UInt8) (n : UInt64) (o : List UInt8) : List UInt8 := if n == 0 then o else o\n'+M+'  put (f x (rd x 0) (put [] 1)) 2\n')
a('out_pair','def f (x : List UInt8) (o : List UInt8) (n : UInt64) : List UInt8 × UInt64 := (o, n)\n'+M+'  let (o, n) := f x (put [] 1) 2;\n  put o n\n')
a('rec3','def upd (a : Buf) (n k : UInt64) : Buf × (UInt64 × UInt64) := (a, (3, k))\n'+M+'  let (a, r) := upd (bpush bnew 8) 1 2;\n  let (n, k) := r;\n  put (put (put [] (bget a 0)) n) k\n')
a('arg_of_param','def f (b : Buf) : Buf := b\ndef g (b : Buf) : UInt64 := bsize (f b)\n'+M+'  put [] (g (bpush bnew 1))\n')
a('borrow_then_id','def f (b : Buf) : Buf := b\ndef g (b : Buf) : Buf := if bsize b == 0 then bnew else f b\n'+M+'  put [] (bsize (g (bpush bnew 1)))\n')
a('word_id','def f (n : UInt64) : UInt64 := n\n'+M+'  put [] (f (rd x 0) + 1)\n')
a('word_dup','def f (n : UInt64) : UInt64 × UInt64 := (n, n)\n'+M+'  let (a, b) := f (rd x 0);\n  put [] (a + b)\n')
a('twice','def f (b : Buf) : Buf := b\n'+M+'  let b := f (f (bpush bnew 1));\n  put [] (bsize b)\n')
a('nop_after_if','def f (b : Buf) (n : UInt64) : Buf :=\n  let c := if n == 0 then b else b;\n  c\n'+M+'  put [] (bsize (f (bpush bnew 1) 0))\n')
a('unused_ret','def f (b : Buf) (n : UInt64) : UInt64 := n\n'+M+'  put [] (f (bpush bnew 1) 4)\n')
a('if_use','def f (b : Buf) (n : UInt64) : UInt64 := if n == 0 then bsize b else bget b 0\n'+M+'  put [] (f (bpush bnew 1) 4)\n')
a('size_then_push','def f (b : Buf) : Buf :=\n  let n := bsize b;\n  bpush b n\n'+M+'  put [] (bsize (f (bpush bnew 1)))\n')
a('borrow_twice','def f (b c : Buf) : UInt64 := bsize b + bsize c\n'+M+'  let b := bpush bnew 1;\n  put [] (f b b)\n')
# --- must stay refused: aliasing
U='def f (b : Buf) (n : UInt64) : Buf × UInt64 := (b, n + 1)\n'
a('res_size',U+'def g (b : Buf) (n : UInt64) : UInt64 :=\n  let (c, k) := f b n;\n  k + bsize c\n'+M+'  put [] (g (bpush bnew 1) (rd x 0))\n')
a('res_push',U+'def g (b : Buf) (n : UInt64) : Buf :=\n  let (c, k) := f b n;\n  let (d, l) := f c k;\n  bpush d l\n'+M+'  put [] (bget (g (bpush bnew 1) (rd x 0)) 1)\n')
a('res_if','def g (b c : Buf) (n : UInt64) : Buf :=\n  let d := if n == 0 then b else c;\n  bpush d 1\n'+M+'  put [] (bsize (g (bpush bnew 1) bnew (rd x 0)))\n')
B='def f (b : Buf) : Buf := b\n'
a('X_alias_id',B+M+'  let b := bpush bnew 1;\n  let c := f b;\n  let d := bpush c 2;\n  put [] (bsize b + bsize d)\n')
a('X_alias_id2',B+'def g (b c : Buf) : UInt64 := bsize (bpush b 1) + bsize c\n'+M+'  let b := bpush bnew 1;\n  put [] (g (f b) b)\n')
a('X_dup','def f (b : Buf) : Buf × Buf := (b, b)\n'+M+'  let (b, c) := f (bpush bnew 1);\n  let d := bpush b 2;\n  put [] (bsize c + bsize d)\n')
a('X_same_var','def f (b c : Buf) : Buf := if bsize c == 0 then b else bpush b 1\n'+M+'  let b := bpush bnew 1;\n  put [] (bsize (f b b))\n')
a('X_pick_dup','def f (b c : Buf) : Buf × Buf := (b, c)\n'+M+'  let b := bpush bnew 1;\n  let (p, q) := f b b;\n  let r := bpush p 2;\n  put [] (bsize q + bsize r)\n')
a('X_loop_dup','def f : Nat → Buf → Buf → Buf × Buf\n  | 0, b, c => (b, c)\n  | n + 1, b, c => f n b b\n'+M+'  let (b, c) := f 2 bnew bnew;\n  let d := bpush b 1;\n  put [] (bsize c + bsize d)\n')
a('X_if_after','def f (b : Buf) (n : UInt64) : Buf := if n == 0 then b else bnew\n'+M+'  let b := bpush bnew 1;\n  let c := bpush (f b 0) 2;\n  put [] (bsize b + bsize c)\n')
a('X_borrowed_ret','def f (b : Buf) : Buf := b\ndef g (b : Buf) : UInt64 :=\n  let c := bpush (f b) 1;\n  bsize c + bsize b\n'+M+'  put [] (g bnew)\n')
for n in ('same_var','same_param'): assert 'X_alias_'+n not in P; P['X_alias_'+n]='\n'.join(l for l in open(f'{V}/fuzz/alias/{n}.lean').read().split('\n') if not l.startswith('--'))+'\n'
def fixed(targets):   # the names of the programs that do not behave as they must
    def one(ns):
        n,s=ns; code={t:cc(*TG[t],s) if t in TG and targets is TG else cc(*targets[t],s) for t in targets}
        if n[:2]=='X_': return n if any(code.values()) else None
        if not all(code.values()): return n
        L=lean(s,n); return None if all(outs(targets[t][0],code[t],n+t)==L for t in targets) else n
    with ThreadPoolExecutor(4) as e: return [n for n in e.map(one,P.items()) if n]
# ---- 2. random programs
RT={'B':'Buf','W':'UInt64','BW':'Buf × UInt64','WB':'UInt64 × Buf','BB':'Buf × Buf'}
def gen(r):
    defs=[]
    def pick(env,t): c=[n for n,k in env if k==t]; return r.choice(c) if c else None
    def ex(t,env,d):
        if t=='W':
            o=r.random(); v=pick(env,'W'); 
            if d>0 and o<.35: return f'(bsize {ex("B",env,d-1)})'
            if d>0 and o<.45: return f'(bget {ex("B",env,d-1)} 0)'
            if d>0 and o<.6: return f'({ex("W",env,d-1)} + {ex("W",env,d-1)})'
            c=[f for f in defs if f[2]=='W']
            if d>0 and o<.7 and c: return call(r.choice(c),env,d)
            return v or '(bsize bnew)'
        o=r.random(); v=pick(env,'B')
        c=[f for f in defs if f[2]=='B']
        if d>0 and o<.4 and c: return call(r.choice(c),env,d)
        if d>0 and o<.6: return f'(bpush {ex("B",env,d-1)} {ex("W",env,d-1)})'
        return v if v and r.random()<.9 else 'bnew'
    def call(f,env,d): return '('+f[0]+''.join(' '+a for a in ([str(r.randint(0,3))] if f[3] else [])+[ex(t,env,d-1) for t in f[1]])+')'
    def res(t,env,d): return '('+', '.join(ex(c,env,d) for c in t)+')' if len(t)==2 else ex(t,env,d)
    def body(t,env,d,ind='  '):
        o=r.random(); s=''
        for k in range(r.choice([0,0,1,1,2])):
            n='pqs'[k]; tt=r.choice('BBW'); z=r.random(); pr=[f for f in defs if len(f[2])==2]
            if pr and z<.45: f=r.choice(pr); s+=f'{ind}let ({n}, {n}2) := {call(f,env,max(d,1))[1:-1]};\n'; env=env+[(n,f[2][0]),(n+'2',f[2][1])]; continue
            v=f'if {ex("W",env,0)} == {r.randint(0,1)} then {ex(tt,env,d)} else {ex(tt,env,d)}' if z>.8 else ex(tt,env,d)
            s+=f'{ind}let {n} := {v};\n'; env=env+[(n,tt)]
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

def called(s): f=re.findall(r'^def (f\d)',s,re.M); return all(len(re.findall(rf'\b{g}\b',re.sub(rf'^def {g}\b.*?(?=^def )','',s,flags=re.M|re.S)))>0 for g in f)
def rules(L):
    G={}
    def part(k):
        fs=[]
        for i in range(k,len(L),4): f=f'{D}/r{i}.src'; open(f,'w').write(L[i]); fs.append(f)
        if not fs: return
        r=sh(['lake','env','lean','--run',R+f'/{V}/own/pass_spec.lean']+fs,text=True,cwd=R+'/Main'); assert r.returncode==0,r.stderr
        for l in r.stdout.strip().split('\n'): n,x=l.split(':',1); assert 'RULES' in x,l; G[int(n[1:-4])]='ALLOW' in x
    with ThreadPoolExecutor(4) as e: list(e.map(part,range(4)))
    assert len(G)==len(L); return G
def rnd(targets,L,G,loose=None):   # loose: the compiler without the final check; what it accepts and the rules allow must be accepted
    def one(i):
        s=L[i]; c={t:cc(*targets[t],s) for t in targets}
        if not any(c.values()):
            if G[i] and loose and cc(RV,loose,s): return 'BAD refused, but the rules allow it',i
            return 'refused, '+('allowed (another stage)' if G[i] else 'forbidden'),i
        if not all(c.values()): return 'BAD targets differ',i
        le=lean(s,f'r{i}')
        if not all(outs(targets[t][0],c[t],f'r{i}{t}')==le for t in targets): return 'BAD output',i
        if not G[i] and called(s): return 'BAD accepted, forbidden',i
        return 'accepted, '+('allowed' if G[i] else 'forbidden in a def nobody calls'),i
    with ThreadPoolExecutor(4) as e: return list(e.map(one,range(len(L))))
# the compiler without the final check (both places of o41 that refuse)
s=open(f'{V}/self_S_input.txt').read(); a='if q == 1 then y else bnew'; b='if r == 0 then bnew else\n'; assert s.count(a)==s.count(b)==1
m=cc(RV,D+'/B2.bin',s.replace(a,'if q == 1 then y else x').replace(b,'if r == 0 then x else\n')); assert m; open(D+'/B2_nocheck.bin','wb').write(m)
bad=fixed(TG); assert not bad,('fixed programs',bad); X=sum(n[:2]=='X_' for n in P)
print(f'fixed: {len(P)-X} accepted = Lean, {X} aliasing programs refused, on',*TG)
L=[gen(random.Random(SEED*100000+i)) for i in range(N)]; G=rules(L); res=rnd(TG,L,G,D+'/B2_nocheck.bin'); C=collections.Counter(k for k,_ in res)
b=[(k,i) for k,i in res if k[:3]=='BAD']; assert not b,(b,L[b[0][1]]); acc=sum(c for k,c in C.items() if k[:3]=='acc'); assert acc*10>=N,C
print(f'random seed {SEED}:',dict(C))
# ---- 3. chains
def chain(n): return 'def g0 (b : Buf) : Buf := b\n'+''.join(f'def g{i} (b : Buf) : Buf := g{i-1} b\n' for i in range(1,n))+M+f'  put [] (bsize (g{n-1} (bpush bnew 1)))\n'
for t in TG:
    c=cc(*TG[t],chain(200)); assert c and outs(TG[t][0],c,'chain'+t)==[b'\1']*len(IN),t
r=sh(RV+[D+'/B2.bin'],chain(1100).encode()); assert b'nano: program refused' in r.stderr and not r.stdout,r; print('chains: 200 defs accepted, 1,100 refused')
# ---- 4. self-test
T={'rv':(RV,D+'/B2_nocheck.bin')}
f=fixed(T); assert {n for n in P if n[:2]=='X_'}<=set(f),f
v=[i for k,i in rnd(T,L,G) if k[:3]=='BAD']; w=[i for i in v if outs(RV,cc(*T['rv'],L[i]),'w')!=lean(L[i],'w')]; assert w
print(f'self-test: without the final check, all {X} aliasing programs and {len(v)} random ones are reported, {len(w)} of them with a wrong output')
print('pass: OK')
