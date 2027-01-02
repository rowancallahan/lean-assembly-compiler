/- trust_closure: the constants a reader must trust for a statement (types of the roots; values of definitions;
constructors/recursors/field types of inductives; TYPES ONLY of theorems). Generic: the importing header is written by
Testing/scripts/trust_closure.sh, which also passes
  TC_ROOTS  space-separated root constants (their TYPES are the statement)
  TC_STOP   space-separated constants not to expand (e.g. `ExprSpec.NoCap` for run (b))
  TC_OUT    output TSV: name, kind, module, first line, last line, via ('t' = reached through a type, 'v' = only via a
            value), parent (the constant it was first reached from; `-` for a root)
Fails loudly on an unknown root. -/
import Lean
open Lean

namespace TrustClosure

/-- constants of `e`, including the structure named by `Expr.proj` (which `getUsedConstants` misses) -/
partial def consts (e : Expr) : NameSet :=
  (go e).run {} |>.2
where go (e : Expr) : StateM NameSet Unit := do
  match e with
  | .const n _ => modify (·.insert n)
  | .app f a => go f; go a
  | .lam _ t b _ | .forallE _ t b _ => go t; go b
  | .letE _ t v b _ => go t; go v; go b
  | .mdata _ b => go b
  | .proj s _ b => modify (·.insert s); go b
  | _ => pure ()

def kindOf : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
  | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .axiomInfo _ => "axiom"

/-- (type-side successors, value-side successors) of one constant -/
def succs (env : Environment) (ci : ConstantInfo) : NameSet × NameSet :=
  let ty := consts ci.type
  match ci with
  | .defnInfo d => (ty, consts d.value)
  | .opaqueInfo d => (ty, consts d.value)
  | .thmInfo _ => (ty, {})
  | .inductInfo d =>
    let extra := (d.ctors ++ d.all ++ [mkRecName ci.name]).filter env.contains
    (extra.foldl (·.insert ·) ty, {})
  | .ctorInfo d => (ty.insert d.induct, {})
  | .recInfo d => (d.all.foldl (·.insert ·) ty, {})
  | _ => (ty, {})

def run : MetaM Unit := do
  let env ← getEnv
  let words (v : String) : IO (List Name) := do
    pure (((← IO.getEnv v).getD "").splitOn " " |>.filter (· ≠ "") |>.map String.toName)
  let roots ← words "TC_ROOTS"
  let stop ← words "TC_STOP"
  let some out ← IO.getEnv "TC_OUT" | throwError "TC_OUT unset"
  for r in roots do unless env.contains r do throwError "unknown root {r}"
  -- BFS; a constant first reached through a type is 't', one reached only through a definition body is 'v'
  let mut via : Std.HashMap Name (Char × Name) := {}
  let mut work : Array (Name × Char × Name) := roots.toArray.map (·, 't', Name.anonymous)
  let mut i := 0
  -- roots contribute their TYPE only (they are theorems or the statement's own constants)
  while i < work.size do
    let (n, k, par) := work[i]!; i := i + 1
    match via.get? n with
    | some ('t', _) => continue
    | some _ => if k == 'v' then continue
    | none => pure ()
    via := via.insert n (k, par)
    if stop.contains n then continue
    let some ci := env.find? n | continue
    let (ts, vs) := succs env ci
    for m in ts do work := work.push (m, k, n)
    for m in vs do work := work.push (m, 'v', n)
  let mut lines : Array String := #[]
  for (n, k, par) in via.toList do
    let some ci := env.find? n | continue
    let mod := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!.toString
      | none => "(current)"
    let (l0, l1) ← match ← findDeclarationRanges? n with
      | some r => pure (r.range.pos.line, r.range.endPos.line)
      | none => pure (0, 0)
    lines := lines.push s!"{n}\t{kindOf ci}\t{mod}\t{l0}\t{l1}\t{k}\t{if par.isAnonymous then "-" else par.toString}"
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
  IO.println s!"trust_closure: {lines.size} constants from {roots}, stop {stop} -> {out}"

end TrustClosure

#eval TrustClosure.run
