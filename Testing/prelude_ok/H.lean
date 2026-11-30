import Quote
import Stuck
open Lean Meta ConLeche ConLeche.Frontend

def F : Nat := 100000
abbrev step (env : Env) (d : ConLeche.Declaration) : CheckM Env :=
  checkDecl .verified (fueledOps .verified F) natOpPinSets env d

def dname (d : ConLeche.Declaration) : String := toString (d.names.head?.getD .anonymous) ++ (match d with
  | .axiomDecl .. => " [ax]" | .defnDecl .. => " [def]" | .thmDecl .. => " [thm]" | .opaqueDecl .. => " [opq]"
  | .basisDecl .. => " [basis]" | .indDecl .. => " [ind]" | .quotDecl .. => " [quot]")

/-- add `def nm : ty := v` straight through the kernel, return ms -/
def kadd (nm : Lean.Name) (ty v : Lean.Expr) (thm := false) : CoreM Nat := do
  let decl := if thm then Lean.Declaration.thmDecl { name := nm, levelParams := [], type := ty, value := v }
    else .defnDecl { name := nm, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }
  let t0 ← IO.monoMsNow
  match (← getEnv).addDeclCore 0 1000000000 decl none with
  | .ok env => setEnv env
  | .error e => throwError "kernel: {e.toMessageData {}}"
  return (← IO.monoMsNow) - t0

/-- samples: indices to time in the kernel -/
def run (path : String) (upto : Nat) (samples : List Nat) : CoreM Unit := do
  let .ok pp := builtinPreludeE | throwError "pre"
  let bytes ← IO.FS.readBinFile path
  let .ok r := parseChunks [bytes] | throwError "parse"
  let ds := preparePrelude pp r.decls
  IO.println s!"records {ds.size}"
  let envT := mkConst ``ConLeche.Env
  let mut env : Env := Env.empty
  for i in [0:min upto ds.size] do
    let d := ds[i]!
    let t0 ← IO.monoMsNow
    let .ok env' := step env d | throwError "native reject at {i} {dname d}"
    let tn := (← IO.monoMsNow) - t0
    if samples.contains i then
      let n0 := env.consts.length
      let newc := env'.consts.take (env'.consts.length - n0)
      assert! env'.consts.drop newc.length == env.consts
      let eN := Lean.Name.mkSimple s!"E{i}"
      let dN := Lean.Name.mkSimple s!"D{i}"
      let cN := Lean.Name.mkSimple s!"C{i}"
      let _ ← kadd eN envT (toExpr env.consts |> mkApp (mkConst ``ConLeche.Env.mk))
      let _ ← kadd dN (mkConst ``ConLeche.Declaration) (toExpr d)
      let _ ← kadd cN (toTypeExpr (α := List ConLeche.ConstantInfo)) (toExpr newc)
      let lhs := mkApp2 (mkConst ``step) (mkConst eN) (mkConst dN)
      let tl := mkApp (mkConst ``ConLeche.Env.consts) (mkConst eN)
      let rhsEnv := mkApp (mkConst ``ConLeche.Env.mk)
        (mkApp3 (mkConst ``List.append [0]) (mkConst ``ConLeche.ConstantInfo) (mkConst cN) tl)
      let cm := mkApp2 (mkConst ``Except [0,0]) (mkConst ``ConLeche.CheckError) envT
      let rhs := mkApp3 (mkConst ``Except.ok [0,0]) (mkConst ``ConLeche.CheckError) envT rhsEnv
      let ty := mkApp3 (mkConst ``Eq [1]) cm lhs rhs
      let tk ← try kadd (Lean.Name.mkSimple s!"S{i}") ty (mkApp2 (mkConst ``Eq.refl [1]) cm rhs) (thm := true)
        catch e =>
          IO.println s!"{i} {dname d}: KERNEL FAIL"
          (stuck lhs 400).run'
          throw e
      IO.println s!"{i} {dname d}: env {n0} +{newc.length}, native(interp) {tn} ms, KERNEL {tk} ms"
      (← IO.getStdout).flush
    env := env'
