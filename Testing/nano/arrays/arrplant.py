#!/usr/bin/env python3
"""plant.py SRC W [NAME ..]: mistakes planted in the rules of the arrays (source tree SRC); hand.py or fuzz.py must report each as a wrong program.  UNPROVEN test glue."""
import os,re,shutil,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); SRC,W=map(os.path.abspath,sys.argv[1:3]); NR=os.path.abspath(H+"/../v2self/numrule"); A="Nano/Parser/ParSpec.lean"; B="Nano/Lexer/SmlSpec.lean"; C="Nano/Lexer/Lex2Spec.lean"; D="Nano/Parser/NumSpec.lean"
P={
"index may be a word":(A,"def isIx : Ty → Bool | .s .ix |","def isIx : Ty → Bool | .s .uw | .s .ix |"),
"any value may be stored":(A,"def stores (k : El) (t : Ty) : Bool := k.real && ((elOf t).any","def stores (k : El) (t : Ty) : Bool := k.real && ((elOf t).any fun _ => true) || ((elOf t).any"),
"ByteArray is an Array UInt8":(A,"    | .uw, .no | .uw, .lt |","    | .ba, .b8 | .b8, .ba | .uw, .no | .uw, .lt |"),
"300 is a byte":(A,"| .b8, .no | .b8, .lt |","| .b8, .no | .b8, .lt | .b8, .bg |"),
"2^32 fits in a UInt32":(A,"| .w32, .bg |","| .w32, .bg | .w32, .hg |"),
"a read is a UInt64":(A,"def elTy : El → Ty | .uw => .s .uw | .w32 => .s .w32","def elTy : El → Ty | .uw => .s .uw | .w32 => .s .uw"),
"a[0]! has its type at once":(D,"  | .pair [.pair [.pair [.pair [.prim 7 _]]]] => true\n",""),
"default lost":(A,"(.prim 7 [a, i]) v]]], elTy k)","(.prim 7 [a, i]) (.const 0)]]], elTy k)"),
"default up to the size":(A,"[.ite 2 i (.prim 6 [a])","[.ite 2 i (.bin 1 (.prim 6 [a]) (.const 1))"),
"Array has get!":(A,"t = 147 ∧ k = .ba ∧","t = 147 ∧"),"ByteArray has getD":(A,"t = 140 ∧ k.real ∧ k ≠ .ba ∧","t = 140 ∧ k.real ∧"),"ByteArray has setIfInBounds":(A,"(t = 150 ∧ k ≠ .ba)","(t = 150)"),
"size to UInt8 without cut":(A,"t = .s .ix ∧ c = 130 then some (.pair [.bin 4 a (.const 255)], .s .b8)","t = .s .ix ∧ c = 130 then some (hide a, .s .b8)"),
"let without a type":(A,"(tyShape t).filter Sh.real","tyShape t"),
"index with a space":(C,"def idx (l : List UInt8) : List UInt64 × List UInt8 := if l.head? = some 91","def idx (l : List UInt8) : List UInt64 × List UInt8 := let l := if l.take 2 = [32, 91] then l.tail else l; if l.head? = some 91"),
"]!= is ]! and !=":(C,"([93, 33, 61], 166), ","([93, 33, 61], 163), "),
"elements in another order":(B,"es.foldl (fun o e","es.reverse.foldl (fun o e"),
"replicate, one too many":(B,"M 81, [6], n, [8], [35], [7], [6], a, [8], [3], [7], [8], [36], [9], R, n, a, [43]]","M 81, [6], n, [8], [35], [7], [6], a, [8], [3], [7], [8], [36], [9], R, n, a, [6], [47], [43], a, [7]]"),
"toList from element 1":(B,"[9], T, [6], M 110, [6], [44], a, [7], [7], a, num1 0,","[9], T, [6], M 110, [6], [44], a, [7], [7], a, num1 1,"),
"a field size is a method":(B,"if own.contains n then post own f (p ++ [[55], n]) r","if false then post own f (p ++ [[55], n]) r"),
}
def lake(d,src,own=False):
    """False: the rules do not build, because one of their own examples (`#guard`) is wrong now"""
    shutil.copy(H+"/../../../lean-toolchain",d); open(d+"/lakefile.toml","w").write(f'name = "chk"\nmoreLeanArgs = ["--tstack=400000"]\n[[lean_lib]]\nname = "Src"\nsrcDir = "{src}"\nroots = ["Nano.Parser.NumSpec"]\nglobs = ["Nano.+", "Spec.+"]\n[[lean_exe]]\nname = "check"\nsrcDir = "{NR}"\nroot = "check"\n')
    b=subprocess.run(["lake","build","check"],cwd=d,capture_output=True,text=True); assert b.returncode==0 or own and ('did not evaluate to `true`' in b.stdout or 'proved that the proposition' in b.stdout),b.stdout[-2500:]; return b.returncode==0
def one(n):
    f,a,b=P[n]; assert a!=b,n; d=f"{W}/{re.sub('[^a-z0-9]','_',n.lower())}"; shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    for x in ("Nano","Spec"): shutil.copytree(f"{SRC}/{x}",f"{d}/{x}",ignore=lambda p,l:[i for i in l if i in ("Cert","SrcLink")])
    s=open(f"{d}/{f}").read(); assert s.count(a)==1,f"the planted mistake no longer fits the rule: {n}"; open(f"{d}/{f}","w").write(s.replace(a,b))
    shutil.copytree(W+"/base/.lake",d+"/.lake")
    if not lake(d,d,True): shutil.rmtree(d+"/.lake"); return n,-1
    k=0; g=0; z=0
    for a in (["hand.py"],["fuzz.py","240","7"]):
        o=subprocess.run([sys.executable,H+"/"+a[0],d+"/.lake/build/bin/check",d+"/c",*a[1:]],capture_output=True,text=True); assert "arrays:" in o.stdout,o.stderr[-1500:]
        k+=sum("WRONG" in l.split()[:1] or " WRONG " in l for l in o.stdout.splitlines()); g+="DIFFERENT" in o.stdout; k+=g if a[0]=="hand.py" else 0
        z+=sum(l.split()[-1:]!=[] and " gap (" in l for l in o.stdout.splitlines()) if a[0]=="hand.py" else 0   # programs that must be taken and are refused now
    shutil.rmtree(d+"/.lake"); return n,(-1-z if z and not k else k)
if __name__=="__main__":
    os.makedirs(W+"/base",exist_ok=True); lake(W+"/base",SRC); bad=0
    with ThreadPoolExecutor(3) as e:
        for n,k in e.map(one,sys.argv[3:] or list(P)): print(f"planted {n:34} wrong programs {k:3}" if k>=0 else f"planted {n:34} an example in the rules fails" if k==-1 else f"planted {n:34} only too strict: refuses {-1-k} that must be taken","" if k else "NOT FOUND",flush=True); bad+=not k
    print("arrays: every planted mistake is found" if not bad else f"arrays: {bad} planted mistakes are not found"); sys.exit(1 if bad else 0)
