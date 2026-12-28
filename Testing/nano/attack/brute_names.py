#!/usr/bin/env python3
"""brute_names.py DIR : which ordinary names does Lean refuse, and where?  Every identifier in the string and name literals of Lean's own source (the pinned toolchain's src/lean), in every place of FORMS,
many to a file, against real Lean.  Prints one line per name that is refused somewhere.  Compare with FOUND below after a change of the Lean version (LEX_KEYWORDS.md, "Names Lean checks"):
a new name goes into Testing/scripts/kwres_gen.py (CHECKED) or names/gen_names.py (EXTRA).  About 7 minutes on 4 cores.  Names that are only refused because several programs share a file
(`a`, `i`, `n`, `w`, `_unary`, `_sizeOf_1`, `_sizeOf_inst`) and the ones nano handles elsewhere (constructors none, some, isTrue, isFalse; TypSpec.badFld) are expected in the output."""
import re,os,sys,subprocess,collections
from multiprocessing import Pool
ROOT=os.path.dirname(os.path.abspath(__file__))+"/../../.."; S=os.path.abspath(sys.argv[1])+"/"; os.makedirs(S+"brute",exist_ok=True)
SRC=subprocess.run(["lean","--print-prefix"],capture_output=True,text=True,check=True,cwd=ROOT).stdout.strip()+"/src/lean"; PRE=open(ROOT+"/Nano/Main/Prelude.lean").read()+"\n"
FOUND="_hyg _root_ _unsafe_rec enumToBitVec enumToBitVec_le eq_iff_enumToBitVec_eq rec given requires ensures main".split()
EXPECTED=FOUND+"a i n w _unary _sizeOf_1 _sizeOf_inst none some isTrue isFalse mk recOn casesOn ctorIdx noConfusion noConfusionType ctorElim ctorElimType ofNat ofNat_ctorIdx".split()
W=set()
for d,_,l in os.walk(SRC):
    for f in l:
        if not f.endswith(".lean"): continue
        t=open(d+"/"+f,errors="replace").read()
        for x in re.findall(r'"([^"\n]{1,60})"',t): W|=set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*",x))          # words of string literals
        for x in re.findall(r"`+([A-Za-z_][A-Za-z0-9_'.]*)",t): W|=set(x.split("."))                          # components of name literals
W={w for w in W if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*",w)}
dec=lambda f:{"".join(chr(int(x)) for x in m.split(",")) for m in re.findall(r"\[((?:\d+, ?)*\d+)\]",open(ROOT+"/Nano/Lexer/"+f).read())}
root,res=dec("NameData.lean"),dec("KwRes.lean")
kw=set("def let UInt64 if then else Nat Buf List UInt8 len' rd len put bnew bsize bget bset bpush have fun where structure inductive true false Bool deriving DecidableEq BEq Repr Inhabited namespace section end open private match with _".split())
W=sorted(w for w in W if w in FOUND or (w not in res and w not in kw)); root-=set(FOUND); print(len(W),"words; not root names:",len([w for w in W if w not in root]))
FORMS={"def":lambda n,i:f"def {n} (a : UInt64) : UInt64 := a + 1","def used":lambda n,i:f"def {n} (a : UInt64) : UInt64 := a + 1\ndef u{i}q (a : UInt64) : UInt64 := {n} a","loop":lambda n,i:f"def {n} : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => {n} n (a + 1)",
 "let":lambda n,i:f"def u{i}q (a : UInt64) : UInt64 := let {n} := a; {n} + 1","param":lambda n,i:f"def u{i}q ({n} w : UInt64) : UInt64 := {n} + w","fun":lambda n,i:f"def u{i}q : UInt64 → UInt64 := fun {n} => {n}","tuple":lambda n,i:f"def u{i}q (a : UInt64) : UInt64 := let ({n}, w) := (a, a); {n} + w","match":lambda n,i:f"def u{i}q (a : UInt64) : UInt64 := match a with | 3 => 1 | {n} => {n}","loop var":lambda n,i:f"def u{i}q : Nat → UInt64 → UInt64\n  | 0, {n} => {n}\n  | i + 1, {n} => u{i}q i ({n} + 1)","pred":lambda n,i:f"def u{i}q : Nat → UInt64 → UInt64\n  | 0, w => w\n  | {n} + 1, w => u{i}q {n} (w + 1)",
 "structure":lambda n,i:f"structure {n} where\n  x : UInt64\n  y : UInt64","enum":lambda n,i:f"inductive {n} where\n  | red | green\n  deriving DecidableEq, Repr, BEq, Inhabited","field":lambda n,i:f"structure U{i}Q where\n  {n} : UInt64\n  zz9 : UInt64\ndef u{i}q (p : U{i}Q) : UInt64 := p.{n}","one field":lambda n,i:f"structure U{i}Q where\n  {n} : UInt64","ctor":lambda n,i:f"inductive U{i}Q where\n  | {n} | zz9\n  deriving DecidableEq, Repr, BEq, Inhabited","ctor 1":lambda n,i:f"inductive U{i}Q where\n  | {n}"}
def job(z):
    F,k,ns=z; f=f"{S}brute/{re.sub(' ','_',F)}{k}.lean"; b=PRE; at={}
    for i,n in ns:
        t=FORMS[F](n,i)+"\n"; s=b.count("\n")+1; b+=t
        for q in range(s,s+t.count("\n")): at[q]=n
    open(f,"w").write(b); r=subprocess.run(["lean","-DmaxErrors=1000000","-Dlinter.all=false",f],capture_output=True,text=True); out={}
    for l,m in re.findall(r"\.lean:(\d+):\d+: error[^:]*: (.*)",r.stdout): out.setdefault(at.get(int(l),"?"+l),m[:90])
    return F,out
if __name__=="__main__":
    J=[]
    for F in FORMS:
        P=[w for w in W if w not in root] if F in("def","def used","loop","structure","enum") else W
        P=list(enumerate(P)); J+=[(F,k,P[k:k+400]) for k in range(0,len(P),400)]
    print(len(J),"files",flush=True); R=collections.defaultdict(dict)
    with Pool(4) as p:
        for F,o in p.imap_unordered(job,J):
            for n,m in o.items(): R[n][F]=m
    for n in sorted(R): print(n,sorted(R[n]),"|",next(iter(R[n].values())))
    new=sorted(set(R)-set(EXPECTED)); gone=sorted(set(FOUND)-set(R)); print("NEW:",new,"NO LONGER REFUSED:",gone); sys.exit(1 if new or gone else 0)
