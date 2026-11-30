import H
open Lean Meta ConLeche ConLeche.Frontend

/-- like `run`, env literals shared incrementally; `pick i d` chooses the records to time in the kernel -/
def run2 (ds : Array ConLeche.Declaration) (pick : Nat → ConLeche.Declaration → Bool) (log : String) : CoreM Unit := do
  let h ← IO.FS.Handle.mk log .write
  let envT := mkConst ``ConLeche.Env
  let _ ← kadd `EB envT (mkApp (mkConst ``ConLeche.Env.mk) (toExpr ([] : List ConLeche.ConstantInfo)))
  let mut envName : Lean.Name := `EB
  let mut envLen := 0
  let mut env : Env := Env.empty
  let mut tk := 0
  let mut tnAll := 0
  for i in [0:ds.size] do
    let d := ds[i]!
    if pick i d then
      -- bring the env literal up to date
      let pend := env.consts.take (env.consts.length - envLen)
      let eN := Lean.Name.mkSimple s!"E{i}"
      let _ ← kadd eN envT (mkApp (mkConst ``ConLeche.Env.mk)
        (mkApp3 (mkConst ``List.append [0]) (mkConst ``ConLeche.ConstantInfo) (toExpr pend)
          (mkApp (mkConst ``ConLeche.Env.consts) (mkConst envName))))
      envName := eN; envLen := env.consts.length
    let t0 ← IO.monoMsNow
    let .ok env' := step env d | throwError "native reject at {i} {dname d}"
    let tn := (← IO.monoMsNow) - t0
    tnAll := tnAll + tn
    if pick i d then
      let n0 := env.consts.length
      let newc := env'.consts.take (env'.consts.length - n0)
      let dN := Lean.Name.mkSimple s!"D{i}"
      let cN := Lean.Name.mkSimple s!"C{i}"
      let _ ← kadd dN (mkConst ``ConLeche.Declaration) (toExpr d)
      let _ ← kadd cN (toTypeExpr (α := List ConLeche.ConstantInfo)) (toExpr newc)
      let lhs := mkApp2 (mkConst ``step) (mkConst envName) (mkConst dN)
      let tl := mkApp (mkConst ``ConLeche.Env.consts) (mkConst envName)
      let rhsEnv := mkApp (mkConst ``ConLeche.Env.mk)
        (mkApp3 (mkConst ``List.append [0]) (mkConst ``ConLeche.ConstantInfo) (mkConst cN) tl)
      let cm := mkApp2 (mkConst ``Except [0,0]) (mkConst ``ConLeche.CheckError) envT
      let rhs := mkApp3 (mkConst ``Except.ok [0,0]) (mkConst ``ConLeche.CheckError) envT rhsEnv
      let ty := mkApp3 (mkConst ``Eq [1]) cm lhs rhs
      let r ← try
          let t ← kadd (Lean.Name.mkSimple s!"S{i}") ty (mkApp2 (mkConst ``Eq.refl [1]) cm rhs) (thm := true)
          tk := tk + t
          pure s!"KERNEL {t} ms"
        catch e => pure s!"KERNEL FAIL {(← e.toMessageData.toString).take 80}"
      h.putStrLn s!"{i} {dname d}: env {n0} +{newc.length}, interp {tn} ms, {r}"
      h.flush
    env := env'
  h.putStrLn s!"DONE records {ds.size}, consts {env.consts.length}, interp total {tnAll} ms, kernel total on picked {tk} ms"

def loadDs (path : String) : IO (Array ConLeche.Declaration) := do
  let .ok pp := builtinPreludeE | throw (IO.userError "pre")
  let bytes ← IO.FS.readBinFile path
  let .ok r := parseChunks [bytes] | throw (IO.userError "parse")
  return preparePrelude pp r.decls
