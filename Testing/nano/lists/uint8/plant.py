#!/usr/bin/env python3
"""plant.py SRC W FILE: mistakes planted in the UInt8 rules of the source tree SRC (FILE: Nano/Parser/ParSpec.lean for version B, Nano/Lexer/U8Spec.lean for A); fuzz.py must notice each one.  UNPROVEN test glue."""
import os,re,shutil,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
SRC,W,F=os.path.abspath(sys.argv[1]),os.path.abspath(sys.argv[2]),sys.argv[3]; H=os.path.dirname(os.path.abspath(__file__))
P={"Nano/Parser/ParSpec.lean":{
 "+ not cut":("if op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 6 then .bin 4 r","if op = 2 ∨ op = 3 ∨ op = 6 then .bin 4 r"),
 "<<< not cut":("if op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 6 then .bin 4 r","if op = 1 ∨ op = 2 ∨ op = 3 then .bin 4 r"),
 "amount not mod 8":("(if op = 6 ∨ op = 7 then .bin 4 b (.const 7) else b)","b"),
 "300 is a byte":("if v < 256 then .lit else .big","if v < 65536 then .lit else .big"),
 "bytes mix with UInt64":("  | .big, .s .uw | .s .uw, .big","  | .s .b8, .s .uw | .s .uw, .s .b8 => some (.s .b8)\n  | .big, .s .uw | .s .uw, .big"),
 "argument mix":("  | .sh s, .s t => s == t\n","  | .sh s, .s t => s == t || (s == .uw && t == .b8)\n"),
 "Nat to UInt8":("if ta = .s .uw ∨ tb = .s .uw then .s .uw else .ar",".s .uw"),
 "type outside not hidden":("| _ => .bin 4 a (.const 255)), .s .uw)","| _ => a), .s .uw)"),
 "toUInt8 not cut":("then some (.bin 4 a (.const 255), .s .b8)","then some (a, .s .b8)"),
},"Nano/Lexer/U8Spec.lean":{
 "+ not cut":("  | [10] | [11] => some { any := true }","  | [10] => some {}\n  | [11] => some { any := true }"),
 "<<< not cut":("some { any := true, term := true, sh := true, dv := false }","some { s with term := true, sh := true, dv := false }"),
 "* then /":("if s.term then none else some { s with dv","if false then none else some { s with dv"),
 "<<< then >>>":("  | _ => if s.sh then none else some s","  | _ => some s"),
 "300 is itself":("if k = U then some (num (a.getD 1 0), r)","if k = U then some (a, r)"),
 "argument mix":("      | some kv => if kv = k then some (a, r) else none","      | some kv => some (a, r)"),
 "Nat to UInt8":("(infO f ds env r).bind fun (kv, _) => if kv ≠ O then none else (at1 f ds env O r)","(infO f ds env r).bind fun (kv, _) => if kv = U then none else (at1 f ds env O r)"),
 "result mix":("if kr ≠ k then none else (argsE","(argsE"),
}}[F]
def one(n):
    a,b=P[n]; d=f"{W}/{re.sub('[^a-z0-9]','_',n.lower())}"; shutil.rmtree(d,ignore_errors=True); os.makedirs(d+"/src")
    for x in ("Nano","Spec"): shutil.copytree(f"{SRC}/{x}",f"{d}/src/{x}",ignore=lambda p,l:[i for i in l if i in ("Cert","SrcLink")])
    f=d+"/src/"+F; s=open(f).read(); assert s.count(a)==1,f"the planted mistake no longer fits the rule: {n}"; open(f,"w").write(s.replace(a,b))
    shutil.copytree(W+"/base/.lake",d+"/.lake"); lake(d,d+"/src")
    o=subprocess.run([sys.executable,H+"/fuzz.py",d+"/.lake/build/bin/check",d+"/c","2400","7"],capture_output=True,text=True); m=re.search(r"wrong (\d+)$",o.stdout,re.M); assert m,o.stderr[-800:]; return n,int(m[1])
def lake(d,src):
    shutil.copy(SRC+"/lean-toolchain",d); open(d+"/lakefile.toml","w").write(f'name = "chk"\nmoreLeanArgs = ["--tstack=400000"]\n[[lean_lib]]\nname = "Src"\nsrcDir = "{src}"\nroots = ["Nano.Parser.NumSpec"]\nglobs = ["Nano.+", "Spec.+"]\n[[lean_exe]]\nname = "check"\nsrcDir = "{SRC}/Testing/nano/v2self/numrule"\nroot = "check"\n')
    b=subprocess.run(["lake","build","check"],cwd=d,capture_output=True,text=True); assert b.returncode==0,b.stdout[-2000:]
os.makedirs(W+"/base",exist_ok=True); lake(W+"/base",SRC); bad=0
with ThreadPoolExecutor(3) as e:
    for n,k in e.map(one,sys.argv[4:] or list(P)): print(f"planted {n:26} wrong programs {k:4}","" if k else "NOT FOUND",flush=True); bad+=not k
print("UInt8: every planted mistake is found" if not bad else f"UInt8: {bad} planted mistakes are not found"); sys.exit(1 if bad else 0)
