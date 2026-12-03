import AlignmentWavefront
import Lean
open Lean

structure St where
  seen : NameHashSet := {}
  exprs : Std.HashSet Expr := {}
  nodes : Nat := 0
  levels : Std.HashSet Level := {}

partial def visitE (e : Expr) : StateM St (Array Name) := do
  let s ← get
  if s.exprs.contains e then return #[]
  modify fun s => { s with exprs := s.exprs.insert e, nodes := s.nodes + 1 }
  match e with
  | .const n ls => do ls.forM fun l => modify fun s => { s with levels := s.levels.insert l }; return #[n]
  | .app f a => return (← visitE f) ++ (← visitE a)
  | .lam _ t b _ | .forallE _ t b _ => return (← visitE t) ++ (← visitE b)
  | .letE _ t v b _ => return (← visitE t) ++ (← visitE v) ++ (← visitE b)
  | .mdata _ b => visitE b
  | .proj _ _ b => visitE b
  | _ => return #[]

def deps (ci : ConstantInfo) : StateM St (Array Name) := do
  let mut r ← visitE ci.type
  if let some v := ci.value? (allowOpaque := true) then r := r ++ (← visitE v)
  match ci with
  | .inductInfo i => r := r ++ i.ctors ++ i.all
  | .ctorInfo c => r := r.push c.induct
  | .recInfo c => do
      r := r ++ c.all
      for rl in c.rules do r := r ++ (← visitE rl.rhs)
  | _ => pure ()
  return r

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "recursor"

def isCore (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => let m := env.header.moduleNames[i.toNat]!
              m.getRoot ∈ [`Init, `Std, `Lean]
  | none => false

#eval show MetaM Unit from do
  let env ← getEnv
  let root := `AlignmentSpec.bandDoublingAlign_equals_getBestAlignment
  let (done, st) := (do
      let mut todo := #[root]
      let mut done : Array Name := #[]
      let mut seen : NameHashSet := {}
      while h : todo.size > 0 do
        let n := todo.back!; todo := todo.pop
        if seen.contains n then continue
        seen := seen.insert n; done := done.push n
        let ci := env.find? n |>.get!
        todo := todo ++ (← deps ci)
      return done : StateM St (Array Name)).run {}
  let mut kinds : Std.HashMap String (Nat × Nat) := {}
  for n in done do
    let k := kind (env.find? n).get!
    let c := if isCore env n then 0 else 1
    let (a, b) := kinds.getD k (0, 0)
    kinds := kinds.insert k (if c == 0 then (a+1, b) else (a, b+1))
  IO.println s!"decls={done.size} core={(done.filter (isCore env)).size} leanalign={(done.filter (!isCore env ·)).size}"
  for (k, (a, b)) in kinds.toList do IO.println s!"kind {k}: core={a} leanalign={b}"
  IO.println s!"unique expr nodes={st.nodes} unique levels={st.levels.size}"
