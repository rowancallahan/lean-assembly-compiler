"""leanrec.py [N]: the type records (Nano/Expr/TypeRec.lean) against REAL LEAN'S OWN view of the declarations: the structures and enums in Lean's environment, in the order of the text,
with their fields and the fields' types, or their constructors with their fields and `==` (the rows `Option T`, which no text declares, are left out).  Programs: what the other scripts of this folder left in $OUT and nano accepts, up to N (default 12, 0 = all) for each work folder and
set of records.  Exit 1 on a difference, also if Lean refuses a program here.  Run it after the others.  Test glue, proves nothing."""
import collections, glob, os, re, shutil, subprocess, sys
from multiprocessing import Pool
import chk
N = int((sys.argv + ["12"])[1]); W = chk.S + "/leanrec"
META = """open Lean Meta in
partial def ty : Expr → MetaM String
  | .const t _ => pure t.getString!
  | .app (.const ``List _) (.const ``UInt8 _) => pure "List UInt8"
  | .app (.const ``Option _) t => return "Option " ++ (← ty t)
  | _ => throwError "a field's type is not known here"
open Lean Meta in
def flds (c : Expr) : MetaM (List String) := forallTelescope c fun xs _ => xs.toList.mapM fun x => do
  let d ← x.fvarId!.getDecl
  pure s!"{d.userName}:{← ty d.type}"
open Lean Meta in
run_meta do
  let env ← getEnv
  let mut a : Array (Nat × Name) := #[]
  for (n, _) in env.constants.map₂.toList do
    if (isStructure env n || (env.find? n matches some (.inductInfo _))) && (`O).isPrefixOf (.mkSimple (n.getRoot.toString.take 1).toString) then
      let some r ← findDeclarationRanges? n | throwError "no range"
      a := a.push (r.range.pos.line * 1000 + r.range.pos.column, n)
  for (_, n) in a.qsort (fun x y => x.1 < y.1) do
    unless isStructure env n do
      let some (.inductInfo v) := env.find? n | throwError "no inductive"
      let has (c : String) := env.contains (.str n.getPrefix s!"inst{c}{n.getString!}")
      let q := if has "DecidableEq" then " deriving DecidableEq" else if has "BEq" then " deriving BEq" else ""
      let f ← v.ctors.mapM fun c => do flds (← getConstInfo c).type
      let cs := (v.ctors.zip f).map fun (c, l) => c.getString! ++ (if f.all (·.isEmpty) then "" else s!"({", ".intercalate l})")
      IO.println s!"REC {n.getPrefix.getRoot} {n.getString!} | {" ".intercalate cs}{q}"
      continue
    let ctor := getStructureCtor env n
    let f ← flds ctor.type
    IO.println s!"REC {n.getPrefix.getRoot} {n.getString!} | {" ".intercalate f}"
"""
def job(a):
    k, fs = a; t = "import Lean\n" + chk.PRE + "\n"
    for j, f in enumerate(fs): t += f"namespace O{j}\n{open(f[:-4] + '.src').read()}\nend O{j}\n"
    p = f"{W}/{k}.lean"; open(p, "w").write(t + META); r = subprocess.run(["lean", p], capture_output=True, text=True); assert r.returncode == 0, (p, r.stdout[:1500], r.stderr[:500])
    L = collections.defaultdict(list); [L[int(i)].append(x) for i, x in re.findall(r"^REC O(\d+) (.*)$", r.stdout, re.M)]; n = 0
    for j, f in enumerate(fs):
        mine = [" | ".join(l.split(" | ")[:2]) for l in open(f).read().splitlines() if l + "\n" != chk.BOOL and not l.startswith("Option ")]; assert L[j] == mine, (f, "Lean", L[j], "records", mine); n += len(mine)
    return n
if __name__ == "__main__":
    shutil.rmtree(W, ignore_errors=True); os.makedirs(W); G = collections.defaultdict(list)
    for f in sorted(glob.glob(chk.S + "/**/*.rec", recursive=True)): G[os.path.dirname(f), open(f).read()].append(f)
    F = [f for v in G.values() for f in (v if N == 0 else v[:: max(1, len(v) // N)][:N])]
    with Pool(4) as pool: n = sum(pool.map(job, [(k, F[i:i + 40]) for k, i in enumerate(range(0, len(F), 40))], chunksize=1))
    print(f"{len(F)} programs, {n} types, {len({r for _, r in G})} different sets of records: Lean has the same names, fields and types in the same order; BAD 0"); assert n > 100
