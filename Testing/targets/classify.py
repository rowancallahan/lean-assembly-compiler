from base import *
import json,collections,re
SMALL={'Nat','Int','Bool','UInt8','UInt16','UInt32','UInt64','Char','Int64','Int32','USize'}
def types(p):
    return {r['type']:r for r in map(json.loads,open(p)) if 'type' in r}
VAR=('T:Array','T:ByteArray','T:String','T:List','T:function','K:recursive','T:Std','T:var')
NOHOF={'PULift.up','Option.some','BEq.mk','Repr.mk','EarlyReturn.runK','Array.mapM','IO.FS.withFile','modify'}
AV_T={'Nat','Int','Bool','Prod','MProd','PProd','Option','PUnit','ForInStep','UInt8','UInt16','UInt32','UInt64','PULift','Unit','Ordering','Empty','Sum','Std.Legacy.Range','Lean.Loop'}
def feats(r,TT,strict=False):
    """blockers of one definition"""
    b=set(); f=r['f']
    def elem(e):
        if e in SMALL: return 'w'
        if e in ('Prod','Option'): return 'p'
        if e in TT:
            return 's' if not any(x.startswith(VAR) for x in TT[e]['f']) else 'n'
        if e=='var': return 'w'
        return 'n'
    for k in f:
        if k.startswith('T:Array<'):
            c=elem(k[8:-1]); 
            b.add('Array of numbers' if c=='w' else 'Array of structures or pairs' if c in 'ps' else 'Array of arrays/strings')
        elif k.startswith('T:List<'):
            if k!='T:List<UInt8>': b.add('List of other things')
        elif k.startswith('T:'):
            t=k[2:]
            if t=='ByteArray': b.add('ByteArray')
            elif t in('String','Char') or t.startswith(('String.','Substring')): b.add('String/Char')
            elif t in('function',): b.add('function parameters')
            elif t in('var','typeconstructor'): b.add('type parameters')
            elif t in('USize',): b.add('USize, Int64, Int32')
            elif t in('Int64','Int32'): b.add('USize, Int64, Int32')
            elif t.startswith('Std.HashMap'): b.add('HashMap')
            elif t in('Fin','Subtype'): b.add('proofs, Fin')
            elif t in('Task','Thunk'): b.add('Task, Thunk')
            elif t.startswith(('IO','EST','System','ST.','EIO')): b.add('IO')
            elif t=='Except': b.add('Except, State, own monads')
            elif t in AV_T or t in TT or r['f'].get('K:struct:'+t): pass
            else: other[t]+=1
        elif k.startswith('K:recursive') : b.add('recursive types')
        elif k.startswith('K:indexed'): b.add('proofs, Fin')
        elif k=='K:funfield': b.add('function fields')
        elif k=='K:paramtype': b.add('type parameters')
        elif k=='K:prooffield': b.add('proofs, Fin')
        elif k=='K:classfield': b.add('type classes')
        elif k.startswith('for:') : 
            m=k.split(':')[-1]; b.add('`for`, `let mut`')
            if m not in('Id','Option','IO'): b.add('Except, State, own monads')
        elif k.startswith('monad:'):
            m=k[6:]
            if m=='Id': b.add('`for`, `let mut`')
            elif m in('IO','BaseIO','EIO'): b.add('IO')
            elif m=='Option': pass
            else: b.add('Except, State, own monads')
        elif k in('localfun','calllocalfun'): b.add('local functions')
        elif k in('P:fun','callvar'): b.add('function parameters')
        elif k in('P:type',): b.add('type parameters')
        elif k in('P:class','ownclassmethod','classparamuse','isinstance'): b.add('type classes')
        elif k=='P:hkt': b.add('Except, State, own monads')
        elif k=='P:proof': b.add('proofs, Fin')
        elif k.startswith('hoflib:'):
            t=k[7:]
            if t not in NOHOF and not t.startswith('String.'): b.add('`fun` to map, foldl, ..')
        elif k.startswith('hofown:'): b.add('function parameters')
        elif k in('rec:wf','rec:partial','rec:other'): b.add('termination_by')
        elif k.startswith('rec:str:'):
            if k[8:] not in('Nat','List'): b.add('recursive types')
        elif k=='match2': b.add('match on two values')
        elif k=='bignum': b.add('numerals above 64 bits')
        elif k.startswith('c:Std.HashMap'): b.add('HashMap')
        elif k.startswith('c:Task.'): b.add('Task, Thunk')
    if 'T:function' in f and not any(k in('P:fun','callvar','K:funfield') or k.startswith('hofown') for k in f):
        b.discard('function parameters')
        if 'IO' not in b: b.add('Except, State, own monads')
    # structures handed over hold arrays: covered by the T:-features of their fields
    if 'function fields' in b: b.discard('function parameters') if not({'P:fun','callvar'}&set(f)) else None
    return b
other=collections.Counter()
def project(name):
    p=name+'.jsonl'; TT=types(p); R,seen,U=load(p)
    if name=='svg': U={n:r for n,r in U.items() if not r['m'].startswith('LeanSvg.Fonts.')}
    B={n:feats(r,TT) for n,r in U.items()}
    # blockers of callees that are no units (derived instances, defaults) go to the caller by calls through them
    def callees(n,vis):
        o=set()
        for c in R[n]['calls']:
            if c in U: o.add(c)
            elif c in R and c not in vis: vis.add(c); o|=callees(c,vis)
        return o
    C={n:callees(n,set())-{n} for n in U}
    return R,U,B,C,TT
def closed(B,C,done):
    """definitions with all blockers in `done` and all callees too"""
    if id(C) not in REV:
        rv=collections.defaultdict(set)
        for n in C:
            for c in C[n]: rv[c].add(n)
        REV[id(C)]=rv
    rv=REV[id(C)]; bad={n for n in B if not B[n]<=done}; st=list(bad)
    while st:
        for m in rv.get(st.pop(),()):
            if m not in bad: bad.add(m); st.append(m)
    return set(B)-bad
REV={}
def merge(ps):
    B={};C={}
    for i,(R,U,b,c,TT) in enumerate(ps):
        for n in b: B[(i,n)]=b[n]; C[(i,n)]={(i,x) for x in c[n]}
    return B,C
if __name__=='__main__':
    S=project('svg'); A=project('align'); print('unknown types',other.most_common(40))
    for nm,P in(('svg',S),('align',A)):
        R,U,B,C,TT=P
        def strict(n):
            f=U[n]['f']
            if B[n]: return False
            return not any(k in f for k in('T:UInt8','T:UInt16','T:UInt32','T:Int')) and ('T:Nat' not in f or ('rec:str:Nat' in f))
        def nonat(n):
            f=U[n]['f']; return not B[n] and not any(k in f for k in('T:UInt8','T:UInt16','T:UInt32','T:Int','T:Nat'))
        t={n for n in B if strict(n)}; B0={n:(set() if n in t else {'x'}) for n in B}
        print(nm,'today',len(t),'closed',len(closed(B0,C,set())),'without Nat at all',sum(map(nonat,B)),[(U[n]['u'],U[n]['m'],U[n]['l'],'Nat' if not nonat(n) else '') for n in t][:70])
    for nm,(B,C) in (('svg',merge([S])),('align',merge([A])),('both',merge([S,A]))):
        cnt=collections.Counter(x for b in B.values() for x in b); al=collections.Counter(next(iter(b)) for b in B.values() if len(b)==1)
        print('\n==',nm,len(B),'free alone',sum(not b for b in B.values()),'closed',len(closed(B,C,set())))
        for x,c in cnt.most_common(): print(f'  {x:32}{c:5}{al[x]:5}')
        done=set(); rest=set(cnt); tr=[]
        while rest:
            # greedy on closed count; ties: on own count, then on need
            best=max(rest,key=lambda x:(len(closed(B,C,done|{x})),sum(b<=done|{x} for b in B.values()),cnt[x])); done.add(best); rest.discard(best)
            tr.append((best,sum(b<=done for b in B.values()),len(closed(B,C,done))))
        for t in tr: print('   ->',*t)
