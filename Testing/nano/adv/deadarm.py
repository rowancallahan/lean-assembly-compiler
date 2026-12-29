"""deadarm.py NAME ..: a field of the wrong type in the arm after a literal `none` (NAME.x86 from prep.sh). Exit 1 if nano accepts what Lean refuses."""
import subprocess, os, sys
BINS = sys.argv[1:] or ["cur"]; os.makedirs("w/v", exist_ok=True)
from concurrent.futures import ThreadPoolExecutor as X
B="structure B where\n  b : Buf\n  n : UInt64\n"; M="def m (i : List UInt8) : List UInt8 := put [] (g (rd i 0) (rd i 1))\n"; H="def g (a c : UInt64) : UInt64 := "
MK="def mk1 (x : UInt64) : B := let z := bpush (bnew 4) x; ⟨z, x⟩\n"
V={ "none, r.b as UInt64":B+H+"let q : Option B := none; match q with | none => 1 | some r => r.b\n"+M,
"param Option B, r.b as UInt64":B+"def f (q : Option B) : UInt64 := match q with | none => 1 | some r => r.b\n"+H+"f none\n"+M,
"some at run time":B+MK+H+"let q : Option B := some (mk1 a); match q with | none => 1 | some r => r.b\n"+M,
"some at run time, param":B+MK+"def f (q : Option B) : UInt64 := match q with | none => 1 | some r => r.b\n"+H+"f (some (mk1 a))\n"+M,
"no option: p.b as UInt64":B+"def f (p : B) : UInt64 := p.b\n"+H+"f ⟨bnew 4, a⟩\n"+M,
"in let: let y : UInt64 := r.b":B+H+"let q : Option B := none; match q with | none => 1 | some r => (let y : UInt64 := r.b; y)\n"+M,
"r.b + 1":B+H+"let q : Option B := none; match q with | none => 1 | some r => r.b + 1\n"+M,
"r.b as argument":B+"def h (a : UInt64) : UInt64 := a\n"+H+"let q : Option B := none; match q with | none => 1 | some r => h r.b\n"+M,
"r.n as Buf":B+"def f (q : Option B) (z : Buf) : Buf := match q with | none => z | some r => r.n\n"+H+"bget (f none (bnew 4)) 0\n"+M,
"r.n as Buf, some":B+MK+"def f (q : Option B) (z : Buf) : Buf := match q with | none => z | some r => r.n\n"+H+"bget (f (some (mk1 a)) (bnew 4)) 0\n"+M,
"Option Buf, r as UInt64":H+"let q : Option Buf := none; match q with | none => 1 | some r => r\n"+M,
"valid: r.n":B+H+"let q : Option B := none; match q with | none => 1 | some r => r.n\n"+M,
"sum: c p => p.b":B+"inductive E where\n  | a (p : B) | z\ndef f (e : E) : UInt64 := match e with | .a p => p.b | .z => 1\n"+H+"f .z\n"+M,
"sum with Buf: a p => p":"inductive E where\n  | a (p : Buf) | z\ndef f (e : E) : UInt64 := match e with | .a p => p | .z => 1\n"+H+"f .z\n"+M,
"Nat field as UInt64":"structure B where\n  b : Nat\n  n : UInt64\n"+H+"let q : Option B := none; match q with | none => 1 | some r => r.b\n"+M,
"Bool field as UInt64":"structure B where\n  b : Bool\n  n : UInt64\n"+H+"let q : Option B := none; match q with | none => 1 | some r => r.b\n"+M,
"structure as UInt64":B+H+"let q : Option B := none; match q with | none => 1 | some r => r\n"+M,
"if arm: r.b":B+H+"let q : Option B := none; match q with | none => 1 | some r => if a < c then r.b else r.b\n"+M}
def run(k):
    i=list(V).index(k); s=V[k]; f=f"w/v/{i}"; open(f+".nano","w").write(s); open(f+".lean","w").write("import Pre\n"+s+"\n#eval m [5, 6]\n")
    r=subprocess.run(["lean","-j1",f+".lean"],capture_output=True,text=True,env=dict(os.environ,LEAN_PATH=".")); L="refuses" if ": error" in r.stdout else r.stdout.strip().split("\n")[-1][:30]; o=[]
    for b in BINS:
        c=subprocess.run(["./shim",b+".x86"],stdin=open(f+".nano","rb"),capture_output=True).stdout
        if not c: o.append("refuses"); continue
        open(f+b+".c","wb").write(c); open(f+".i","wb").write(bytes([5,6])); subprocess.run(["./nanorun",f+b+".c",f+".i",f+b+".o","1024"],capture_output=True); o.append(str(list(open(f+b+".o","rb").read())))
    return f"{'WRONG' if L=='refuses' and any(x!='refuses' for x in o) else 'ok':6}{k:36} Lean {L:12} {o}"
with X(4) as p: R = list(p.map(run, V))
print("\n".join(R)); sys.exit(any(r.startswith("WRONG") for r in R))
