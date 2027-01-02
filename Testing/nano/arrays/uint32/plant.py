#!/usr/bin/env python3
"""plant.py SRC W [NAME ..]: mistakes planted in the rules of `UInt32` (source tree SRC); fuzz.py must report each as a wrong program.  UNPROVEN test glue."""
import os,re,shutil,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); SRC,W=map(os.path.abspath,sys.argv[1:3]); NR=os.path.abspath(H+"/../../v2self/numrule"); A="Nano/Parser/ParSpec.lean"; B="Nano/Lexer/BldSpec.lean"; C="Nano/Lexer/PrjSpec.lean"
WO="byteOp 31 4294967295 op a b, .s .w32"
WI="let r := Nd.bin op a (if op = 6 ∨ op = 7 then .bin 4 b (.const 31) else b); if op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 6 then .bin 4 r (.const 4294967295) else r"
def W1(a,b): assert a in WI; return f"({WI.replace(a,b)}), .s .w32"
P={
"no cut after a sum":(A,WO,W1("op = 1 ∨ ","")),"no cut after a difference":(A,WO,W1("op = 2 ∨ ","")),"no cut after a product":(A,WO,W1("op = 3 ∨ ","")),"no cut after <<<":(A,WO,W1("∨ op = 6 then .bin 4 r","then .bin 4 r")),
"cut to 31 bits":(A,WO,W1("4294967295","2147483647")),"amount of >>> not mod 32":(A,WO,W1("op = 6 ∨ op = 7","op = 6")),"amount mod 64":(A,WO,W1("31","63")),
"toUInt32 without cut":(A,"c = 132 ∧ t = .s .uw then some (.pair [.bin 4 a (.const 4294967295)], .s .w32)","c = 132 ∧ t = .s .uw then some (hide a, .s .w32)"),"toUInt8 of UInt32 without cut":(A,"c = 130 ∧ (t = .s .uw ∨ t = .s .w32) then some (.pair [.bin 4 a (.const 255)], .s .b8)","c = 130 ∧ (t = .s .uw ∨ t = .s .w32) then some (if t = .s .w32 then hide a else .pair [.bin 4 a (.const 255)], .s .b8)"),
"mix with UInt64":(A,"  | .s .huge, .s .uw | .s .uw, .s .huge => some (.s .uw)","  | .s .huge, .s .uw | .s .uw, .s .huge | .s .w32, .s .uw => some (.s .uw)"),
"byte and UInt32 the same":(A,"  | .lit, .s .w32 | .s .w32, .lit |","  | .s .b8, .s .w32 | .s .w32, .s .b8 | .lit, .s .w32 | .s .w32, .lit |"),
"element may be a UInt32":(A,"(c = 131 ∧ t = .s .b8)","(c = 131 ∧ (t = .s .b8 ∨ t = .s .w32))"),"put takes a UInt32":(A,"if t = 134 then (pArgs","if t = 134 ∨ t = 42 then (pArgs"),
"argument UInt32 for UInt64":(A,"  | .sh .w32, .s .big |","  | .sh .uw, .s .w32 | .sh .w32, .s .big |"),"2^32 is no large number":(A,"else if v < 2 ^ 32 then .s .big","else if v ≤ 2 ^ 32 then .s .big"),
"toUInt32 of a UInt32":(A,"else if c = 132 ∧ t = .s .b8 then","else if c = 132 ∧ (t = .s .b8 ∨ t = .s .w32) then"),
}
def lake(d,src,own=False):
    """False: the rules do not build, because one of their own examples (`#guard`) is wrong now"""
    shutil.copy(H+"/../../../../lean-toolchain",d); open(d+"/lakefile.toml","w").write(f'name = "chk"\nmoreLeanArgs = ["--tstack=400000"]\n[[lean_lib]]\nname = "Src"\nsrcDir = "{src}"\nroots = ["Nano.Parser.NumSpec"]\nglobs = ["Nano.+", "Spec.+"]\n[[lean_exe]]\nname = "check"\nsrcDir = "{NR}"\nroot = "check"\n')
    b=subprocess.run(["lake","build","check"],cwd=d,capture_output=True,text=True); assert b.returncode==0 or own and 'did not evaluate to `true`' in b.stdout,b.stdout[-2500:]; return b.returncode==0
def one(n):
    f,a,b=P[n]; assert a!=b,n; d=f"{W}/{re.sub('[^a-z0-9]','_',n.lower())}"; shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    for x in ("Nano","Spec"): shutil.copytree(f"{SRC}/{x}",f"{d}/{x}",ignore=lambda p,l:[i for i in l if i in ("Cert","SrcLink")])
    s=open(f"{d}/{f}").read(); assert s.count(a)==1,f"the planted mistake no longer fits the rule: {n}"; open(f"{d}/{f}","w").write(s.replace(a,b))
    shutil.copytree(W+"/base/.lake",d+"/.lake")
    if not lake(d,d,True): shutil.rmtree(d+"/.lake"); return n,-1
    o=subprocess.run([sys.executable,H+"/fuzz.py",d+"/.lake/build/bin/check",d+"/c","600","7"],capture_output=True,text=True); assert "UInt32:" in o.stdout,o.stderr[-1500:]
    k=sum(l.startswith("WRONG") for l in o.stdout.splitlines()); shutil.rmtree(d+"/.lake"); return n,k
if __name__=="__main__":
    os.makedirs(W+"/base",exist_ok=True); lake(W+"/base",SRC); bad=0
    with ThreadPoolExecutor(3) as e:
        for n,k in e.map(one,sys.argv[3:] or list(P)): print(f"planted {n:34} wrong programs {k:3}" if k>=0 else f"planted {n:34} an example in the rules fails","" if k else "NOT FOUND",flush=True); bad+=not k
    print("UInt32: every planted mistake is found" if not bad else f"UInt32: {bad} planted mistakes are not found"); sys.exit(1 if bad else 0)
