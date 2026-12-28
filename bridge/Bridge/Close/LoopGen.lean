/- Bridge.Close.LoopGen (CLOSE-B-LOOPS): **the loop step's value IS the generator's.**
`tr (Gen.genDef nS ty val).1.val = loopValX nS cj rest res z s` for a loop-shaped `val`
(`λ (rest with the counter at place cj). Nat.casesOn (λ _. res) counter z (λ k. s)`). -/
import Bridge.Close.Kinds

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.Gen
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Real.Tiny (natC succC)

theorem lamTele_foldr (f a : X) : ∀ ts : List X, lamTele (ts.foldr .lam (.app f a)) = (ts, .app f a)
  | [] => rfl
  | t :: ts => by simp [lamTele, lamTele_foldr f a ts]

theorem tr_lamX' (b : X) : ∀ ts : List X, tr (genDef.lamX' ts b) = Gen.lamV (ts.map tr) (tr b)
  | [] => rfl
  | t :: ts => by
    show Expr.lam (tr t) (tr (genDef.lamX' ts b)) ⟨.never⟩ = _
    rw [tr_lamX' b ts]; rfl

theorem tr_piX' (r : X) : ∀ ts : List X, tr (genDef.piX' ts r) = piV (ts.map tr) (tr r)
  | [] => rfl
  | t :: ts => by
    show Expr.forallE (tr t) (tr (genDef.piX' ts r)) ⟨.never⟩ = _
    rw [tr_piX' r ts]; rfl

theorem tr_apps : ∀ (xs : List X) (f : X), tr (ExprSpec.apps f xs) = Engine.apps (tr f) (xs.map tr)
  | [], _ => rfl
  | x :: xs, f => tr_apps xs (.app f x)

theorem bvarsE_range : ∀ n : Nat, (List.range n).map (fun i => Expr.bvar (n - 1 - i)) = bvarsE n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, bvarsE, ← bvarsE_range n]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, Expr.bvar.injEq]; omega

/-- **the generator's stored value of a loop def is `loopValX`** (the counter at place `cj`, `fi` from the inside) -/
theorem genDef_loopVal (nS : String) (ty : X) (cj fi : Nat) (rest : List Sh) (hc : cj + fi = rest.length) (res : Sh) (M0 T0 z s : X) :
    tr (genDef nS ty (((mv cj (Sh.nt :: rest)).map shTy).foldr .lam
      (.app (.app (.app (.app (.c "Nat.casesOn" [1]) (.lam M0 (shTy res))) (.bv fi)) z) (.lam T0 s)))).1.val =
      loopValX nS cj rest res z s := by
  have hg : ((mv cj (Sh.nt :: rest)).map shTy).reverse[fi]? = some (.c "Nat" []) := by
    rw [← List.map_reverse, List.getElem?_map, mv_rev_get hc]; rfl
  have hs : loopShape (((mv cj (Sh.nt :: rest)).map shTy).foldr .lam
      (.app (.app (.app (.app (.c "Nat.casesOn" [1]) (.lam M0 (shTy res))) (.bv fi)) z) (.lam T0 s))) =
      some ((mv cj (Sh.nt :: rest)).map shTy, fi, shTy res, z, s) := by
    simp only [loopShape, lamTele_foldr]
    simp only [Gen.spine, List.nil_append, List.cons_append, hg, beq_self_eq_true, ite_true]
  have hp : ((mv cj (Sh.nt :: rest)).map shTy).length - 1 = rest.length := by simp [mv_length]
  have hcj : rest.length - fi = cj := by omega
  have hfi : rest.length - cj = fi := by omega
  have hr : ((mv cj (Sh.nt :: rest)).map shTy).eraseIdx cj = rest.map shTy := by
    rw [← mv_map, List.map_cons]; exact mv_eraseIdx (by simp; omega)
  have hv : (((List.range (rest.length + 1)).eraseIdx cj).map (fun i => X.bv (rest.length - i))).map tr = (bvarsE (rest.length + 1)).eraseIdx cj := by
    rw [List.map_map, ← bvarsE_range, List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ, List.map_append, List.map_take, List.map_drop]; rfl
  have ht : ((mv cj (Sh.nt :: rest)).map shTy).map tr = mv cj (natC :: rest.map trS) := by
    rw [List.map_map, show natC = trS Sh.nt from rfl, ← List.map_cons (f := trS), mv_map]; rfl
  simp only [genDef, hs, hp, hcj, hr]
  simp only [tr_lamX', tr_apps, hv, ht, loopValX, loopVal, loopHead, List.length_map, hfi, zRemap, sRemap]
  simp only [List.map_cons, List.map_nil, Engine.apps, tr, tr_lamX', tr_piX', List.map_map]
  rfl

/-- **the loop step's statements are `defEqs`' `n.zero` / `n.succ`** -/
theorem defEqs_loop (sig : String → Option (List Sh × Sh)) (k : Nat) (nS : String) (ty val : X) (ps : List Sh) (fi : Nat)
    (res : Sh) (ls : List Nat) (Mo T0 z s : X) (hs : sigTy ty = some (ps, res))
    (hb : strip ps.length val =
      some (.app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T0 s))) (hc : ps.reverse[fi]? = some Sh.nt) :
    ∃ tz tsu aux, defEqs sig k (nS, ty, val) = tz :: tsu :: aux ∧ tz.n = (trName nS).str "zero" ∧
      tsu.n = (trName nS).str "succ" ∧ tz.stmt = stmtZ nS (placeOf ps fi) (restOf ps fi) res z (loopZPos ls Mo fi) ∧
      tsu.stmt = stmtS nS (placeOf ps fi) (restOf ps fi) res s (loopSPos ls Mo fi z T0) := by
  obtain ⟨h1, h2⟩ := at_place hc
  have hfi : (restOf ps fi).length - placeOf ps fi = fi := by
    have h2 : placeOf ps fi + fi = (restOf ps fi).length := h2
    omega
  simp only [defEqs, hs, hb, hc, ite_true, List.cons_append, List.nil_append]
  refine ⟨_, _, _, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [stmtZ, hfi, ← h1]; rfl
  · simp only [stmtS, hfi, ← h1]; rfl

end Bridge.Close
