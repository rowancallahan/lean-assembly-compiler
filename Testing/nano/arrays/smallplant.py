#!/usr/bin/env python3
"""smallplant.py SRC W [NAME ..]: mistakes planted in the rules of the small forms and of the tuples with enums (SmlSpec.lean in the source tree SRC); small.py or tuples.py must report each as a wrong program.  UNPROVEN test glue."""
import os,re,shutil,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); SRC,W=map(os.path.abspath,sys.argv[1:3]); L="Nano/Lexer/"; NR=os.path.abspath(H+"/../v2self/numrule")
P={
"proposition used as a Bool":("∧ only c [] r2 then","then"),
"comparison with && not a Bool":("∧ occ [[64], [65]] E 0 = false then","then"),
"proposition behind a new let":("(p == [LET] && r.head? == some [9])","(p == [LET])  || (p == [LET] || r.head? == some [13])"),
"names may be equal":("  | a :: r => (a == [14, 1, 95, 0] || !r.contains a) && dist r","  | _ :: r => dist r"),
"@& anywhere":("if a = [8] ∨ a = [17] then (amp r).map (a :: ·) else none","(amp r).map (a :: ·)"),
"clause names in another order":("clauses (gs.flatMap (·.1)) false b 0","clauses (gs.flatMap (·.1)).reverse false b 0"),
"tuple in another order":("  | [a, b] => [[LET], [6], a, [15], b, [7], [9], U, [13]]","  | [a, b] => [[LET], [6], b, [15], a, [7], [9], U, [13]]"),
"tuple, one part twice":("  | a :: b :: c :: ns => [[LET], [6], a, [15], U,","  | a :: b :: c :: ns => [[LET], [6], b, [15], U,"),
"min as an argument":("(OpSpec.fn a).isSome ∧ argPos p = false","(OpSpec.fn a).isSome"),
"min, first operand twice":("[a, x, y, [7]]","[a, x, x, [7]]"),
"tuple types, only the first part compared":("t.findIdx? (· == (A, B))","t.findIdx? (·.1 == A)"),
"pair as any structure":("(prs f (.br 1 :: st) r).map ([[100], FA, [9]] ++ ·)","(prs f (.br 1 :: st) r).map ([[102]] ++ ·)"),
"parts of a pair, one name for both":("| .br (n + 1) :: st => if comma 0 r then (prs f (.br (n + 2) :: st) r).map ([[15], FB, [9], [100], FA, [9]] ++ ·) else (prs f (.br (n + 1) :: st) r).map ([[15], FB, [9]] ++ ·)","| .br (n + 1) :: st => if comma 0 r then (prs f (.br (n + 1) :: st) r).map ([[15], FB, [9]] ++ ·) else (prs f (.br (n + 1) :: st) r).map ([[15], FB, [9]] ++ ·)"),
"let of a pair, parts swapped":("[[LET], a, [9], PY, [13], [LET], PT, [9], PZ, [13]]","[[LET], a, [9], PZ, [13], [LET], PT, [9], PY, [13]]"),
"let of a pair, names may be equal":("if dist (x :: y :: ns) = false then none\n","if false then none\n"),
"pair pattern, names may be equal":("| some (x :: y :: ns, [19] :: r2) => if dist (x :: y :: ns) then","| some (x :: y :: ns, [19] :: r2) => if true then"),
"pair pattern ends its match":("([[18], PT, [19]] ++ parts (x :: y :: ns) ++ ·)","([[18], PT, [19]] ++ parts [y, x] ++ ·)"),
}
REFUSES={"comparison with && not a Bool"}  # no wrong program, but programs that must be taken are refused
def one(n):
    a,b=P[n]; d=f"{W}/{re.sub('[^a-z0-9]','_',n.lower())}"; shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    for x in ("Nano","Spec"): shutil.copytree(f"{SRC}/{x}",f"{d}/{x}",ignore=lambda p,l:[i for i in l if i in ("Cert","SrcLink")])
    f=[f for f in ("SmlSpec.lean","TypSpec.lean") if open(f"{d}/{L}{f}").read().count(a)==1]; assert len(f)==1,f"the planted mistake no longer fits the rule: {n}"; f=f"{d}/{L}{f[0]}"; s=open(f).read(); open(f,"w").write(s.replace(a,b))
    shutil.copytree(W+"/base/.lake",d+"/.lake"); lake(d,d)
    o=subprocess.run([sys.executable,H+"/small.py",d+"/.lake/build/bin/check",d+"/c","600","7"],capture_output=True,text=True); assert "small forms:" in o.stdout,o.stderr[-1500:]
    o2=subprocess.run([sys.executable,H+"/tuples.py",d+"/.lake/build/bin/check",d+"/t","400","7"],capture_output=True,text=True); assert "tuples:" in o2.stdout,o2.stderr[-1500:]
    return n,sum(l.startswith("WRONG") for l in (o.stdout+o2.stdout).splitlines()),sum(l.startswith("NOT TAKEN") for l in o.stdout.splitlines())
def lake(d,src):
    shutil.copy(H+"/../../../lean-toolchain",d); open(d+"/lakefile.toml","w").write(f'name = "chk"\nmoreLeanArgs = ["--tstack=400000"]\n[[lean_lib]]\nname = "Src"\nsrcDir = "{src}"\nroots = ["Nano.Parser.NumSpec"]\nglobs = ["Nano.+", "Spec.+"]\n[[lean_exe]]\nname = "check"\nsrcDir = "{NR}"\nroot = "check"\n')
    b=subprocess.run(["lake","build","check"],cwd=d,capture_output=True,text=True); assert b.returncode==0,b.stdout[-2500:]
os.makedirs(W+"/base",exist_ok=True); lake(W+"/base",SRC); bad=0
with ThreadPoolExecutor(3) as e:
    for n,k,t in e.map(one,sys.argv[3:] or list(P)): ok=t>0 and k==0 if n in REFUSES else k>0; print(f"planted {n:40} wrong programs {k:3}, not taken {t:3}","" if ok else "NOT FOUND",flush=True); bad+=not ok
print("small forms: every planted mistake is found" if not bad else f"small forms: {bad} planted mistakes are not found"); sys.exit(1 if bad else 0)
