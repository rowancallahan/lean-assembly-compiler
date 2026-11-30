import H2
open Lean Meta ConLeche ConLeche.Frontend

/-- one fold step -/
theorem foldl_step {e e' e'' : Env} {d : ConLeche.Declaration} {ds : List ConLeche.Declaration}
    (h1 : step e d = .ok e') (h2 : ds.foldlM step e' = .ok e'') :
    (d :: ds).foldlM step e = .ok e'' := by
  rw [List.foldlM_cons, h1]; exact h2

theorem foldl_nil (e : Env) : ([] : List ConLeche.Declaration).foldlM step e = .ok e := rfl

/-- `checkDeclsPure` at the fold -/
theorem pure_of_fold {ds : List ConLeche.Declaration} {e : Env}
    (h : ds.foldlM step Env.empty = .ok e) :
    checkDeclsPure .verified (fueledOps .verified F) natOpPinSets ds = .ok e := h

/-- Kernel-check the first `n` records one theorem each (`pfx.S{i} : step E{i} D{i} = .ok E{i+1}`, by `Eq.refl`),
then chain them into `pfx.ok : checkDeclsPure .verified (fueledOps .verified F) natOpPinSets pfx.L0 = .ok pfx.E{n}`. -/
def runChain (pfx : Lean.Name) (ds : Array ConLeche.Declaration) (n : Nat) (log : String) : CoreM Unit := do
  let h ← IO.FS.Handle.mk log .write
  let nm (s : String) (i : Nat) : Lean.Name := .str pfx s!"{s}{i}"
  let envT := mkConst ``ConLeche.Env
  let declT := mkConst ``ConLeche.Declaration
  let listD := mkApp (mkConst ``List [0]) declT
  let cm := mkApp2 (mkConst ``Except [0,0]) (mkConst ``ConLeche.CheckError) envT
  let ok (e : Lean.Expr) := mkApp3 (mkConst ``Except.ok [0,0]) (mkConst ``ConLeche.CheckError) envT e
  let _ ← kadd (nm "E" 0) envT (mkConst ``ConLeche.Env.empty)
  let mut env : Env := Env.empty
  let mut tk := 0
  let n := min n ds.size
  for i in [0:n] do
    let d := ds[i]!
    let .ok env' := step env d | throwError "native reject at {i} {dname d}"
    let newc := env'.consts.take (env'.consts.length - env.consts.length)
    let _ ← kadd (nm "D" i) declT (toExpr d)
    let _ ← kadd (nm "E" (i+1)) envT (mkApp (mkConst ``ConLeche.Env.mk)
      (mkApp3 (mkConst ``List.append [0]) (mkConst ``ConLeche.ConstantInfo) (toExpr newc)
        (mkApp (mkConst ``ConLeche.Env.consts) (mkConst (nm "E" i)))))
    let rhs := ok (mkConst (nm "E" (i+1)))
    let ty := mkApp3 (mkConst ``Eq [1]) cm (mkApp2 (mkConst ``step) (mkConst (nm "E" i)) (mkConst (nm "D" i))) rhs
    let t ← kadd (nm "S" i) ty (mkApp2 (mkConst ``Eq.refl [1]) cm rhs) (thm := true)
    tk := tk + t
    h.putStrLn s!"{i} {dname d}: env {env.consts.length} +{newc.length}, KERNEL {t} ms"; h.flush
    env := env'
  -- the list and the chain, from the back
  let fold (l e : Lean.Expr) := mkApp7 (mkConst ``List.foldlM [0,0,0]) (mkApp (mkConst ``Except [0,0]) (mkConst ``ConLeche.CheckError))
    (mkApp (mkConst ``Except.instMonad [0,0]) (mkConst ``ConLeche.CheckError)) envT declT (mkConst ``step) e l
  let eN := mkConst (nm "E" n)
  let _ ← kadd (nm "L" n) listD (mkApp (mkConst ``List.nil [0]) declT)
  let _ ← kadd (nm "T" n) (mkApp3 (mkConst ``Eq [1]) cm (fold (mkConst (nm "L" n)) eN) (ok eN))
    (mkApp (mkConst ``foldl_nil) eN) (thm := true)
  for j in [0:n] do
    let i := n - 1 - j
    let _ ← kadd (nm "L" i) listD (mkApp3 (mkConst ``List.cons [0]) declT (mkConst (nm "D" i)) (mkConst (nm "L" (i+1))))
    let t ← kadd (nm "T" i) (mkApp3 (mkConst ``Eq [1]) cm (fold (mkConst (nm "L" i)) (mkConst (nm "E" i))) (ok eN))
      (mkApp7 (mkConst ``foldl_step) (mkConst (nm "E" i)) (mkConst (nm "E" (i+1))) eN (mkConst (nm "D" i))
        (mkConst (nm "L" (i+1))) (mkConst (nm "S" i)) (mkConst (nm "T" (i+1)))) (thm := true)
    tk := tk + t
  let some pf := (← getEnv).find? ``pure_of_fold | throwError "pure_of_fold"
  let okTy := pf.type.bindingBody!.bindingBody!.bindingBody!.instantiateRev #[mkConst (nm "L" 0), eN, mkConst (nm "T" 0)]
  let t ← kadd (.str pfx "ok") okTy
    (mkApp3 (mkConst ``pure_of_fold) (mkConst (nm "L" 0)) eN (mkConst (nm "T" 0))) (thm := true)
  h.putStrLn s!"DONE {n} records, {env.consts.length} constants, kernel total {tk + t} ms"
