"""main_path.py: the main path of lean-svg (what ran, and the inline definitions and constants in it), and per definition what today's nano does not have.  Measuring tool."""
import sys, os; X0=os.environ["W"]; sys.path.insert(0,X0); os.chdir(X0); sys.argv=["x"]; exec(open(X0+"/classify.py").read().split("if __name__")[0]); import ran as X
import base
def today(r,b):
    """what stops it with today's compiler: classify.py's features, and numbers, which that list took as there"""
    b=set(b); f=r['f']; k=set(f)
    if any(x.startswith('ar:Nat') or (x.startswith('c:Nat.') and not x.startswith(('c:Nat.dec','c:Nat.ble','c:Nat.beq','c:Nat.lt','c:Nat.le','c:Nat.succ','c:Nat.zero'))) or x in('c:UInt8.toNat','c:UInt64.toNat','c:UInt32.toNat','c:UInt64.ofNat','c:UInt8.ofNat','c:UInt32.ofNat','c:UInt8.ofNatLT') for x in k): b.add('`Nat` arithmetic')
    if 'T:Int' in k or any(x.startswith(('c:Int.','ar:Int:')) for x in k): b.add('`Int`')
    if k&{'T:UInt32','T:UInt16'}: b.add('UInt32, UInt16')
    if any(x.startswith('monad:Option') or (x.startswith('for:') and x.endswith(':Option')) for x in k): b.add('`do` with Option')
    return b
def one(k,b):
    r={'f':{k:1}}; return (feats(r,TT)|today(r,()))&b
R,U,B,C,TT=project('svg2'); R=R
B={n:today(U[n],B[n]) for n in U}
BIG={'LeanSvg.Svg.opacityToU8','LeanSvg.Render.opacityQ','LeanSvg.F32.ofRat'}
for n in BIG: assert n in B,n; B[n].add('numbers above 64 bits')
# the path: what ran, and what the compiler put into it (inline definitions and constants, which have no function that runs)
P={n for n in X.E if n in U}; st=list(P)
while st:
    for c in R[st.pop()]['calls']:
        if c in U and c not in P and (X.INL.get(c) or X.AR.get(c)==0): P.add(c); st.append(c)
def first(n):
    for k in U[n]['ord']:
        o=one(k,B[n])
        if o: return sorted(o)[0]
    return 'numbers above 64 bits' if B[n]=={'numbers above 64 bits'} else '?' if B[n] else 'nothing'
if __name__=='__main__':
    print('ran',len({n for n in X.E if n in U}),'not units',sorted(n for n in X.E if n not in U)[:20]); print('path',len(P),collections.Counter(U[n]['m'] for n in P).most_common(40))
    print('first',collections.Counter(first(n) for n in P).most_common()); print('unknown order',[ (n,B[n]) for n in P if first(n)=='?'])
    print('need',collections.Counter(x for n in P for x in B[n]).most_common()); print('free today',sorted(n for n in P if not B[n])); print('free today, all of svg',sum(not b for b in B.values()),sorted(n for n in B if not B[n]))
