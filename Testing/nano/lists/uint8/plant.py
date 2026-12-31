#!/usr/bin/env python3
"""plant.py SRC W: mistakes planted in the UInt8 rules of the source tree SRC; fuzz.py must notice each one.  A mistake that only refuses more is not one for this file (people.py counts what is taken).  UNPROVEN test glue."""
import os,re,shutil,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
SRC,W=os.path.abspath(sys.argv[1]),os.path.abspath(sys.argv[2]); H=os.path.dirname(os.path.abspath(__file__))
PS,BL="Nano/Parser/ParSpec.lean","Nano/Lexer/BldSpec.lean"
P={ # name: file, the rule, the mistake
 "+ not cut":(PS,"if op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 6 then .bin 4 r","if op = 2 ∨ op = 3 ∨ op = 6 then .bin 4 r"),
 "<<< not cut":(PS,"if op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 6 then .bin 4 r","if op = 1 ∨ op = 2 ∨ op = 3 then .bin 4 r"),
 "amount not mod 8":(PS,"(if op = 6 ∨ op = 7 then .bin 4 b (.const 7) else b)","b"),
 "300 is a byte":(PS,"if v < 256 then .lit else .s .big","if v < 65536 then .lit else .s .big"),
 "bytes mix with UInt64":(PS,"  | .s .big, .s .uw | .s .uw, .s .big =>","  | .s .b8, .s .uw | .s .uw, .s .b8 => some (.s .b8)\n  | .s .big, .s .uw | .s .uw, .s .big =>"),
 "argument mix":(PS,"  | .sh s, .s t => s == t\n","  | .sh s, .s t => s == t || (s == .uw && t == .b8)\n"),
 "type outside not hidden":(PS,"def hide (a : Nd) : Nd := .pair [.pair [.pair [a]]]","def hide (a : Nd) : Nd := a"),
 "toUInt8 not cut":(PS,"then some (.pair [.bin 4 a (.const 255)], .s .b8)","then some (hide a, .s .b8)"),
 "plain numbers computed as words":(PS,"  if isU ta ∧ isU tb then some (.bin op a b, .s .uw)","  if ta = .lit ∧ tb = .lit then some (.bin op a b, .lit) else if isU ta ∧ isU tb then some (.bin op a b, .s .uw)"),
 "type of an element not checked":(BL,"then [6] ++ C ++ [6, 6] ++ D ++ [6]","then [6] ++ C ++ [6, 6, 6]"),
}
def one(n):
    F,a,b=P[n]; d=f"{W}/{re.sub('[^a-z0-9]','_',n.lower())}"; shutil.rmtree(d,ignore_errors=True); os.makedirs(d+"/src")
    for x in ("Nano","Spec"): shutil.copytree(f"{SRC}/{x}",f"{d}/src/{x}",ignore=lambda p,l:[i for i in l if i in ("Cert","SrcLink")])
    f=d+"/src/"+F; s=open(f).read(); assert s.count(a)==1,f"the planted mistake no longer fits the rule: {n}"; open(f,"w").write(s.replace(a,b))
    shutil.copytree(W+"/base/.lake",d+"/.lake"); lake(d,d+"/src")
    o=subprocess.run([sys.executable,H+"/fuzz.py",d+"/.lake/build/bin/check",d+"/c","2400","7"],capture_output=True,text=True); m=re.search(r"wrong (\d+)$",o.stdout,re.M); assert m,o.stderr[-800:]; return n,int(m[1])
def lake(d,src):
    shutil.copy(SRC+"/lean-toolchain",d); open(d+"/lakefile.toml","w").write(f'name = "chk"\nmoreLeanArgs = ["--tstack=400000"]\n[[lean_lib]]\nname = "Src"\nsrcDir = "{src}"\nroots = ["Nano.Parser.NumSpec"]\nglobs = ["Nano.+", "Spec.+"]\n[[lean_exe]]\nname = "check"\nsrcDir = "{SRC}/Testing/nano/v2self/numrule"\nroot = "check"\n')
    b=subprocess.run(["lake","build","check"],cwd=d,capture_output=True,text=True); assert b.returncode==0,b.stdout[-2000:]
os.makedirs(W+"/base",exist_ok=True); lake(W+"/base",SRC); bad=0
with ThreadPoolExecutor(3) as e:
    for n,k in e.map(one,sys.argv[3:] or list(P)): print(f"planted {n:26} wrong programs {k:4}","" if k else "NOT FOUND",flush=True); bad+=not k
print("UInt8: every planted mistake is found" if not bad else f"UInt8: {bad} planted mistakes are not found"); sys.exit(1 if bad else 0)
