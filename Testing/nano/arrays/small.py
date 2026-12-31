#!/usr/bin/env python3
"""small.py CHECK W N SEED: step 1 of ARRAYS.md, the small forms (`@&`, heads with named arrows and parameters in front of the `:`, `let (a, b, c)`, a comparison in a `let`), rules against Lean, verdicts and values.  UNPROVEN test glue."""
import collections,os,random,re,sys; H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H+"/../lists"); import both
both.INP=[[],[1,2,3],[7,7,7],[200,3,9],[0,255,1]]
M="def m (x : List UInt8) : List UInt8 := "; A="(rd x 0) (rd x 1) (rd x 2)"
def P2(b,sep="\n  "): return "def f (a b c : UInt64) : UInt64 :="+sep+b+"\n"+M+f"put [] (f {A})"
V={ # must be accepted
"cmp let":P2("let q := a < b\n  if q then 1 else 2"),"cmp let ge":P2("let q := a ≥ b\n  if q then 1 else 2"),"cmp let sums":P2("let q := a + 1 > b * 2\n  if q then a else b"),"cmp let twice":P2("let q := a < b\n  (if q then 1 else 2) + (if q then 3 else 4)"),
"cmp two lets":P2("let q := a < b\n  let r := b < c\n  if q then (if r then 1 else 2) else 3"),"cmp and":P2("let q := a < b ∧ b < c\n  if q then 1 else 2"),"cmp &&":P2("let q := a < b && b < c\n  if q then 1 else 2"),"cmp or":P2("let q := a < b ∨ b ≤ c\n  if q then 1 else 2"),
"cmp in value":P2("let q := a < b\n  let r := if q then b else a\n  r + 1"),"cmp hidden":P2("let q := a < b\n  let d := if q then a else 4\n  let q2 := d < c\n  if q2 then d else 0"),
"triple":"def g (a : UInt64) : UInt64 × UInt64 × UInt64 := (a, a + 1, a * 2)\n"+P2("let (p, q, r) := g a\n  p + q * r"),"four":"def g (a : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 := (a, a + 1, a * 2, 7)\n"+P2("let (p, q, r, s) := g a\n  p + q * r - s"),
"triple _":"def g (a : UInt64) : UInt64 × UInt64 × UInt64 := (a, a + 1, a * 2)\n"+P2("let (_, q, _) := g a\n  q"),"triple twice":"def g (a : UInt64) : UInt64 × UInt64 × UInt64 := (a, a + 1, a * 2)\n"+P2("let (p, q, r) := g a\n  let (p, s, t) := g (p + q + r)\n  p * s + t + q"),
"triple if":"def g (a : UInt64) : UInt64 × UInt64 × UInt64 := (a, a + 1, a * 2)\n"+P2("let (p, q, r) := if a < b then g a else g b\n  p + q * r"),"triple literal":P2("let (p, q, r) := (b, c, a)\n  p + q * r"),"triple Buf":"def g (o : Buf) (a : UInt64) : Buf × UInt64 × Buf := (bpush o a, a, bpush bnew 3)\n"+P2("let (p, q, r) := g bnew a\n  bget p 0 + q * bget r 0"),
"triple nested":"def g (a : UInt64) : UInt64 × UInt64 × UInt64 := (a, a + 1, a * 2)\n"+P2("let (p, q, r) := g (let (u, v, w) := g b; u + v + w)\n  p + q * r"),
"amp":"def f (a b : @& Bytes) (i : UInt64) : UInt64 := rd a i + rd b i\n"+M+"put [] (f (put [] 3) (put [] 4) 0)","amp Buf":"def f (a : @& Buf) : UInt64 := bget a 0\n"+M+"put [] (f (bpush bnew 3))",
"head":"def f (a : UInt64) : Nat → UInt64 → UInt64\n  | 0, b => a + b\n  | n + 1, b => f a n (b * 3 + a)\n"+M+"put [] (f (rd x 0) 3 (rd x 1))","head two":"def f (a b : UInt64) (o : Buf) : Nat → UInt64 → UInt64\n  | 0, c => a + b * c + bget o 0\n  | n + 1, c => f b a o n (c + 1)\n"+M+"put [] (f 1 2 (bpush bnew 4) 3 (rd x 1))",
"head named":"def f (a : UInt64) : (fuel : Nat) → (b c : UInt64) → UInt64\n  | 0, b, c => a + b - c\n  | n + 1, b, c => f a n c (b + 1)\n"+M+"put [] (f (rd x 0) 3 (rd x 1) 9)","head named only":"def f : (fuel : Nat) → (b c : UInt64) → UInt64\n  | 0, b, c => b - c\n  | n + 1, b, c => f n c (b + 1)\n"+M+"put [] (f 3 (rd x 1) 9)",
"head named no loop":"def f (a : UInt64) : (b c : UInt64) → UInt64\n  | b, c => a + b - c\n"+M+"put [] (f (rd x 0) (rd x 1) 9)","head fun":"def f (a : UInt64) : (b : UInt64) → UInt64 := fun b => a + b\n"+M+"put [] (f (rd x 0) (rd x 1))","head match inside":"def f (a : UInt64) : Nat → UInt64 → UInt64\n  | 0, b => a + b\n  | n + 1, b => match b with\n    | 3 => f a n 4\n    | _ => f a n (b + 1)\n"+M+"put [] (f (rd x 0) 3 (rd x 1))",
"head pair":"def f (a : UInt64) : (n : Nat) → (b : UInt64) → UInt64 × UInt64\n  | 0, b => (a, b)\n  | n + 1, b => f a n (b + a)\n"+M+"let (p, q) := f (rd x 0) 3 (rd x 1); put (put [] p) q","head amp":"def f (o : @& Bytes) (a : UInt64) : (n : Nat) → (b : UInt64) → UInt64\n  | 0, b => b + a\n  | n + 1, b => f o a n (b + rd o b)\n"+M+"put [] (f (put [] 3) (rd x 0) 3 0)",
"head Nat fixed":"def f (k : Nat) (a : UInt64) : Nat → UInt64 → UInt64\n  | 0, b => b + a\n  | n + 1, b => f k a n (b + 2)\n"+M+"put [] (f 5 (rd x 0) 3 0)","head structure":"structure P where\n  a : UInt64\n  b : UInt64\ndef f (p : P) : (n : Nat) → (b : UInt64) → UInt64\n  | 0, b => b + p.a\n  | n + 1, b => f p n (b + p.b)\n"+M+"put [] (f { a := 1, b := rd x 0 } 3 0)",
"min max":P2("min a (max b c)"),"max min l":P2("max (min a b) c"),"min sums":P2("min (a + b) (b * c)"),"min if":P2("min a (if b < c then b else c)"),"min byte":"def f (a b : UInt8) : UInt8 := min a (b + 100)\n"+M+"[f (rd x 0).toUInt8 (rd x 1).toUInt8]","min call":"def g (a : UInt64) : UInt64 := a * 3\n"+P2("min (g a) (g (max b (c + 1)))"),
"all":"def g (a : UInt64) : UInt64 × UInt64 × UInt64 := (a, a + 1, a * 2)\ndef f (o : @& Bytes) (l : UInt64) : (n : Nat) → (i s : UInt64) → UInt64\n  | 0, _, s => s\n  | n + 1, i, s =>\n    let (p, q, _) := g (rd o i)\n    let c := p < l\n    if c then f o l n (i + 1) (s + q) else f o l n (i + 1) (s + p)\n"+M+"put [] (f (put (put [] (rd x 0)) 9) 5 2 0 0)"}
X={ # hand-written, whatever the verdict: never wrong
"prop == true":P2("let q := a < b\n  if q == true then 1 else 2"),"prop !":P2("let q := a < b\n  if !q then 1 else 2"),"prop ¬":P2("let q := a < b\n  if ¬ q then 1 else 2"),"prop and":P2("let q := a < b\n  if q ∧ a < c then 1 else 2"),"prop as argument":"def g (c : Bool) : UInt64 := if c then 1 else 2\n"+P2("let q := a < b\n  g q"),"prop ==":P2("let q := a < b\n  let r := b < c\n  if q == r then 1 else 2"),
"prop let":P2("let q := a < b\n  let r := q\n  if r then 1 else 2"),"prop result":"def f (a b : UInt64) : Bool :=\n  let q := a < b\n  q\n"+M+"if f 1 2 then [1] else []","prop tuple":"def g (a : UInt64) : UInt64 × UInt64 × UInt64 := (a, a, a)\n"+P2("let q := a < b\n  let (q, r, s) := g a\n  if q < 3 then 1 else 2"),
"prop shadow":P2("let q := a < b\n  let q := a + 1\n  if q < 3 then 1 else 2"),"prop shadow param":P2("let a := a < b\n  if a then 1 else 2"),"eq == true":P2("let q := a = b\n  if q == true then 1 else 2"),"eq ==":P2("let q := a = b\n  let r := b = c\n  if q == r then 1 else 2"),"eq == let":P2("let q := a = b\n  let r := q == true\n  if r then 1 else 2"),"eq plain":P2("let q := a = b\n  if q then 1 else 2"),"ne plain":P2("let q := a ≠ b\n  if q then 1 else 2"),"eq !":P2("let q := a = b\n  if !q then 1 else 2"),
"mix":P2("let q := a < b && b < c ∧ a < c\n  if q then 1 else 2"),"not cmp":P2("let q := ¬ a < b\n  if q then 1 else 2"),"not cmp b":P2("let q := !(a < b)\n  if q then 1 else 2"),"paren cmp":P2("let q := (a < b)\n  if q then 1 else 2"),
"triple of pair":"def g (a : UInt64) : UInt64 × UInt64 := (a, a + 1)\n"+P2("let (p, q, r) := g a\n  p"),"triple same name":"def g (a : UInt64) : UInt64 × UInt64 × UInt64 := (a, a + 1, a * 2)\n"+P2("let (p, p, r) := g a\n  p"),"triple paren":"def g (a : UInt64) : UInt64 × UInt64 × UInt64 := (a, a + 1, a * 2)\n"+P2("let (p, (q, r)) := g a\n  p + q * r"),"triple left":"def g (a : UInt64) : (UInt64 × UInt64) × UInt64 := ((a, a + 1), a * 2)\n"+P2("let (p, q, r) := g a\n  p"),"triple left ok":"def g (a : UInt64) : (UInt64 × UInt64) × UInt64 := ((a, a + 1), a * 2)\n"+P2("let ((p, q), r) := g a\n  p + r"),
"min in let":P2("let d := max (a - 1) (b / 2)\n  d + min d (c + 1)"),"min three":P2("min (max a (min b (c + 1))) (a + 3)"),"min in if":P2("if min a (b + 1) < c then 1 else 2"),"min let":P2("min a (let d := b + 1; d * d)"),"min three operands":P2("min a (b + 1) c"),"min argument":"def g (a : UInt64) : UInt64 := a\n"+P2("g min a (b + 1)"),"min argument ok":"def g (a : UInt64) : UInt64 := a\n"+P2("g (min a (b + 1))"),"min pair":P2("min a (b, c)"),"min typed":P2("min a (3 : UInt64)"),"min numbers":P2("min (3 - 5) (a + 1)"),"min numbers only":P2("min (3 - 5) (4)"),"min numbers byte":"def f (a : UInt8) : UInt8 := min (3 - 5) a\n"+M+"[f (rd x 0).toUInt8]","min 300 byte":"def f (a : UInt8) : UInt8 := min a (200 + 100)\n"+M+"[f (rd x 0).toUInt8]","min conv":P2("min a (b).toUInt8"),"min conv 2":"def f (a : UInt8) (b : UInt64) : UInt8 := min a (b).toUInt8\n"+M+"[f 3 (rd x 0)]","min Nat":"def f (a b : Nat) : Nat := min a (b)\n"+M+"if f 1 2 == 1 then [1] else []","min user":"def f (min : UInt64) (a : UInt64) : UInt64 := a + (min)\n"+M+"put [] (f 1 2)","min user 2":"def f (min : UInt64) (a : UInt64) : UInt64 := min (a)\n"+M+"put [] (f 1 2)","min infix":P2("a + min b (c + 1) * 2"),"min minus":P2("a - min b (c)"),"min Buf":"def f (a b : Buf) : Buf := min a (b)\n"+M+"put [] (bget (f bnew bnew) 0)","min one":P2("(min a (b + 1)"),"min partial":P2("min (a + 1)"),
"amp twice":"def f (a : @& @& Buf) : UInt64 := bget a 0\n"+M+"put [] (f (bpush bnew 3))","amp value":P2("let q := @& a\n  q"),"amp result":"def f (a : Buf) : @& UInt64 := bget a 0\n"+M+"put [] (f (bpush bnew 3))","amp arrow":"def f : @& Buf → UInt64 := fun a => bget a 0\n"+M+"put [] (f (bpush bnew 3))","amp second":"def f : UInt64 → @& Buf → UInt64 := fun b a => bget a b\n"+M+"put [] (f 0 (bpush bnew 3))",
"head shadow":"def f (a : UInt64) : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, b => f a n (b * 3 + a)\n"+M+"put [] (f (rd x 0) 3 (rd x 1))","head shadow n":"def f (n : UInt64) : Nat → UInt64 → UInt64\n  | 0, b => b\n  | n + 1, b => f b n (b * 3)\n"+M+"put [] (f (rd x 0) 3 (rd x 1))","head missing arg":"def f (a : UInt64) : Nat → UInt64 → UInt64\n  | 0, b => b\n  | n + 1, b => f n (b * 3)\n"+M+"put [] (f 1 3 (rd x 1))",
"head name used":"def f (a : UInt64) : (n : Nat) → (b : UInt64) → UInt64\n  | 0, c => b\n  | n + 1, b => f a n b\n"+M+"put [] (f 1 3 4)","head dependent":"def f (a : UInt64) : (T : Nat) → (b : T) → UInt64\n  | 0, b => a\n  | n + 1, b => a\n"+M+"[]","head three clauses":"def f (a : UInt64) : Nat → UInt64 → UInt64\n  | 0, 3 => a\n  | 0, b => b\n  | n + 1, b => f a n (b * 3)\n"+M+"put [] (f 1 3 (rd x 1))","head decreasing other":"def f (a : UInt64) (k : Nat) : Nat → UInt64 → UInt64\n  | 0, b => b\n  | n + 1, b => f a n k b\n"+M+"put [] (f 1 3 3 (rd x 1))","head same names":"def f (a a : UInt64) : Nat → UInt64 → UInt64\n  | 0, b => a + b\n  | n + 1, b => f 1 a n b\n"+M+"put [] (f 1 2 3 4)","head _":"def f (_ : UInt64) : Nat → UInt64 → UInt64\n  | 0, b => b\n  | n + 1, b => f 1 n b\n"+M+"put [] (f 1 3 4)",
"head or":"def f (a : UInt64) : Nat → UInt64 → UInt64\n  | 0, b | 1, b => a + b\n  | n + 2, b => f a n b\n"+M+"put [] (f 1 3 4)"}
R=random.Random(0)
def e(v,k):
    if k==0 or R.random()<.3: return R.choice(v+["1","3","200"])
    if R.random()<.15: return f"({R.choice(['min','max'])} {e(v,k-1)} {e(v,k-1)})"
    return f"({e(v,k-1)} {R.choice(['+','-','*','%','&&&'])} {e(v,k-1)})"
def cmp(v): return f"{e(v,1)} {R.choice(['<','>','≤','≥','<=','>='])} {e(v,1)}"
def body(v,k,g):
    s="";v=list(v);q=[]
    for i in range(R.randint(0,k)):
        r=R.random()
        if r<.35: n=f"q{i}"; s+=f"let {n} := {cmp(v)}{R.choice(['','',' ∧ '+cmp(v),' || '+cmp(v)])}; "; q.append(n)
        elif r<.7:
            ns=R.sample(["a","b","p","r","s","_"],R.choice([3,3,4])); s+=f"let ({', '.join(ns)}) := {'g' if len(ns)==3 else 'h'} {e(v,1)}; "; v=[x for x in v if x not in ns]+[x for x in ns if x!="_"]; q=[x for x in q if x not in ns]
        elif q: n=R.choice(["a","p","y"]); s+=f"let {n} := if {R.choice(q)} then {e(v,1)} else {e(v,1)}; "; v=[x for x in v if x!=n]+[n]
    return s,v,q
def prog():
    fx=R.sample(["a","b","c"],R.randint(0,2)); vy=R.sample(["i","j","k"],R.randint(1,2)); o=R.random()<.3
    par="".join(f" ({n} : UInt64)" for n in fx) if R.random()<.5 else (f" ({' '.join(fx)} : UInt64)" if fx else ""); par=(" (o : @& Bytes)" if o else "")+par
    if R.random()<.5: ty=f"({R.choice(['fuel','n'])} : Nat) → "+(f"({' '.join(vy)} : UInt64) → " if R.random()<.6 else "UInt64 → "*len(vy))
    else: ty="Nat → "+"UInt64 → "*len(vy)
    s,v,q=body(fx+vy,3,0); r=e(v,2)+(f" + rd o {R.choice(v)}" if o else "")
    if q: r=f"if {q[-1]} then {r} else {e(v,1)}"
    s1,v1,q1=body(fx+vy,3,0); call=f"f {'o ' if o else ''}{' '.join(e(v1,1) if R.random()<.3 or f not in v1 else f for f in fx)} n {' '.join(e(v1,1) for _ in vy)}"
    if q1: call=f"if {R.choice(q1)} then {call} else {e(v1,1)}"
    return f"def g (a : UInt64) : UInt64 × UInt64 × UInt64 := (a + 1, a * 3, a % 7)\ndef h (a : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 := (a, a + 1, a * 3, a % 7)\ndef f{par} : {ty}UInt64\n  | 0, {', '.join(vy)} => {s}{r}\n  | n + 1, {', '.join(vy)} => {s1}{call}\n{M}let y := f {'(put (put [] 5) 9) ' if o else ''}{' '.join(R.choice(['(rd x 0)','(rd x 1)','4']) for _ in fx)} 3 {' '.join(R.choice(['(rd x 1)','(rd x 2)','7']) for _ in vy)}; put (put [] y) (y >>> 8)\n"
def hurt(t):
    w=re.findall(r"\w+|@&|:=|=>|→|[^\w\s]|\s+",t); i=[j for j,x in enumerate(w) if x.strip() and x!="def"]; a=R.choice(i); k=R.choice(["swap","drop","dup","rep","rep","rep"])
    if k=="swap": b=R.choice(i); w[a],w[b]=w[b],w[a]
    elif k=="drop": w[a]=""
    elif k=="dup": w[a]+=" "+w[a]
    else: w[a]=R.choice(["a","b","n","q0","q1","f","0","(","<","==",", ","@&","min","_","Nat","(a : UInt64)","let"])
    return "".join(w)
def programs(N,seed): R.seed(seed); return [prog() if i%2 else hurt(prog()) for i in range(N)]
if __name__=="__main__":
    CHK,W,N,seed=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]); n=[*V,*X]; T=[t+"\n" for t in [*V.values(),*X.values()]]+programs(N,seed); C=collections.Counter(); bad=0; gap=[]
    for i,(t,(a,w),(b,err)) in enumerate(zip(T,both.nano(CHK,W,T),both.lean(W,T))):
        s="WRONG" if a is not None and a!=b else "same" if a is not None else "gap" if b is not None else "both refuse"; k="must" if i<len(V) else "hand" if i<len(n) else "right" if (i-len(n))%2 else "spoiled"; C[k+" "+s]+=1; bad+=s=="WRONG"
        if s=="WRONG" and bad<15: print("WRONG",n[i] if i<len(n) else f"{W}/{i}.lean",repr(a)[:60],repr(b or err)[:90])
        if s=="gap" and i<len(n): gap.append((n[i],w[:9]))
        if k=="must" and s!="same": print("NOT TAKEN",n[i],w[:40],"" if b else "Lean: "+str(err)[:80]); bad+=1
    print("refused, valid:",gap); print("small forms:",dict(sorted(C.items())),"bad",bad); assert N<100 or C["right same"]*3>N//2,"too few accepted"; sys.exit(1 if bad else 0)
