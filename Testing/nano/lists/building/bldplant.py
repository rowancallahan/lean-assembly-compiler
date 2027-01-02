#!/usr/bin/env python3
"""bldplant.py W: mistakes planted in the rules of the building stage (BldSpec.lean); rules.py must notice each one.  UNPROVEN test glue."""
import os,re,shutil,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); R=os.path.abspath(H+"/../../../.."); W=os.path.abspath(sys.argv[1])
# not in the list, because a later stage refuses the same programs: nano's own words as an element, `put.toUInt8` (`RES`)
# HARMLESS: a `let` that begins with the output itself.  The rules then take a wrong text, but ownership refuses it; that is checked: no wrong program, and at least 10 that only ownership stops (18 when written).  If ownership becomes laxer, this fails
HARMLESS={"let on the output":("(if own then y else NIL)","(if own then y else O)")}
P={  # name: (old, new)
 "shift":("(n && (a == [28] || a == [29]))","false"),
 "match behind ++":("else if p = 2 ∧ a = MATCH then true","else if p = 3 ∧ a = MATCH then true"),
 "open let":("if ¬cp ∧ typed e.length (v.length + 1) v = false then none else",""),
 "let list lost":("(if own then y else NIL)","NIL"),
 "call on the output":("([6] ++ a ++ w ++ [30, 31, 7] ++ w', r2)","([6] ++ a ++ w ++ O ++ [7] ++ w', r2)"),
 "copy":("(if a = cx.inp then API else APP)","APP"),
 "branch":("([32] ++ w ++ [33] ++ w1 ++ [34] ++ w2, r3)\n      else if a = [PUT]","([32] ++ w ++ [33] ++ w2 ++ [34] ++ w1, r3)\n      else if a = [PUT]"),
 "last part":("some (w ++ p ++ q, r1)","some (p ++ q, r1)"),
}
def one(n):
    a,b=(P|HARMLESS)[n]; d=f"{W}/{re.sub('[^a-z]','_',n)}"; shutil.rmtree(d,ignore_errors=True); os.makedirs(d+"/src")
    for x in ("Nano","Spec"): shutil.copytree(f"{R}/{x}",f"{d}/src/{x}",ignore=lambda p,l:[i for i in l if i in ("Cert","SrcLink")])
    f=d+"/src/Nano/Lexer/BldSpec.lean"; s=open(f).read(); assert s.count(a)==1,f"the planted mistake no longer fits the rule: {n}"; open(f,"w").write(s.replace(a,b))
    shutil.copytree(W+"/base/.lake",d+"/.lake"); shutil.copy(R+"/lean-toolchain",d); lake(d,d+"/src")
    o=subprocess.run([sys.executable,H+"/rules.py",d+"/.lake/build/bin/check",d+"/c","600","7"],capture_output=True,text=True)
    k=sum(l.startswith("WRONG") for l in o.stdout.splitlines()); assert k or "building, rules" in o.stdout or "AssertionError" in o.stderr,o.stderr[-1000:]; few="AssertionError" in o.stderr
    if n in HARMLESS:   # the programs that the right rules and ownership take, and here only ownership refuses
        v=[{l.split()[0]:l.split()[1] for l in subprocess.run([c+"/.lake/build/bin/check",d+"/c/list",d+"/c/inp","own"],capture_output=True,text=True,check=True).stdout.splitlines()} for c in (W+"/base",d)]
        own=sum(v[0][x]=="ok" and v[1][x]=="own" for x in v[0]); assert k==0 and own>=10,f"{n}: {k} wrong programs, {own} refused by ownership alone"; print(f"harmless {n:20} refused by ownership {own:4}",flush=True)
    return n,k,few
def lake(d,src):
    open(d+"/lakefile.toml","w").write(f'name = "chk"\nmoreLeanArgs = ["--tstack=400000"]\n[[lean_lib]]\nname = "Src"\nsrcDir = "{src}"\nroots = ["Nano.Parser.NumSpec"]\nglobs = ["Nano.+", "Spec.+"]\n[[lean_exe]]\nname = "check"\nsrcDir = "{R}/Testing/nano/v2self/numrule"\nroot = "check"\n')
    b=subprocess.run(["lake","build","check"],cwd=d,capture_output=True,text=True); assert b.returncode==0,b.stdout[-2000:]
os.makedirs(W+"/base",exist_ok=True); shutil.copy(R+"/lean-toolchain",W+"/base"); lake(W+"/base",R); bad=0
with ThreadPoolExecutor(3) as e:
    for n,k,few in e.map(one,sys.argv[2:] or [*P,*HARMLESS]):
        if n in HARMLESS: continue
        print(f"planted {n:20} wrong programs {k:4}","(too few accepted)" if few else "","" if k or few else "NOT FOUND",flush=True); bad+=not (k or few)
print("building: every planted mistake is found" if not bad else f"building: {bad} planted mistakes are not found"); sys.exit(1 if bad else 0)
