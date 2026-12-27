/- Bridge.Close.LoopGen (CLOSE-B-LOOPS): **the loop step's value IS the generator's.**
`tr (Gen.genDef nS ty val).1.val = loopValX nS cj rest res z s` for a loop-shaped `val`
(`λ nt rest. Nat.casesOn (λ _. res) fuel z (λ k. s)`). -/
import Bridge.Close.Loop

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

theorem tr_foldl_app : ∀ (p : Nat) (g : X),
    tr ((List.range p).foldl (fun g i => .app g (.bv (p - 1 - i))) g) = Engine.apps (tr g) (bvarsE p)
  | 0, _ => rfl
  | p + 1, g => by
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    have e : (fun (g : X) (i : Nat) => X.app g (.bv (p + 1 - 1 - (i + 1)))) =
        fun g i => X.app g (.bv (p - 1 - i)) := by
      funext g i; congr 2; omega
    show tr (List.foldl (fun g i => X.app g (.bv (p + 1 - 1 - (i + 1)))) _ _) = _
    rw [e, tr_foldl_app p]; rfl

/-- **the generator's stored value of a loop def is `loopValX`** -/
theorem genDef_loopVal (nS : String) (ty : X) (rest : List Sh) (res : Sh) (M0 T0 z s : X) :
    tr (genDef nS ty (((mv cj (Sh.nt :: rest)).map shTy).foldr .lam
      (.app (.app (.app (.app (.c "Nat.casesOn" [1]) (.lam M0 (shTy res))) (.bv rest.length)) z) (.lam T0 s)))).1.val =
      loopValX nS cj rest res z s := by
  have hs : loopShape (((mv cj (Sh.nt :: rest)).map shTy).foldr .lam
      (.app (.app (.app (.app (.c "Nat.casesOn" [1]) (.lam M0 (shTy res))) (.bv rest.length)) z) (.lam T0 s))) =
      some ((mv cj (Sh.nt :: rest)).map shTy, shTy res, z, s) := by
    simp only [loopShape, lamTele_foldr]
    simp [Gen.spine, shTy]
  simp only [genDef, hs]
  simp only [List.map_cons, List.drop_one, List.tail_cons, List.length_map, tr_lamX', tr_foldl_app, List.map_map,
    ExprSpec.apps, List.foldl_cons, List.foldl_nil]
  simp only [tr, tr_lamX', tr_piX', List.map_map, loopValX, loopVal, loopHead, List.length_map]
  rfl

/-- **the loop step's statements are `defEqs`' `n.zero` / `n.succ`** -/
theorem defEqs_loop (sig : String → Option (List Sh × Sh)) (k : Nat) (nS : String) (ty val : X) (rest : List Sh)
    (res : Sh) (ls : List Nat) (Mo T0 z s : X) (hs : sigTy ty = some (Sh.nt :: rest, res))
    (hb : strip (rest.length + 1) val =
      some (.app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv rest.length)) z) (.lam T0 s))) :
    ∃ tz tsu aux, defEqs sig k (nS, ty, val) = tz :: tsu :: aux ∧ tz.n = (trName nS).str "zero" ∧
      tsu.n = (trName nS).str "succ" ∧ tz.stmt = stmtZ nS cj rest res z (loopZPos ls Mo rest.length) ∧
      tsu.stmt = stmtS nS cj rest res s (loopSPos ls Mo rest.length z T0) := by
  simp only [defEqs, hs, List.length_cons, hb, List.head?_cons, and_self, ite_true, List.tail_cons,
    List.cons_append, List.nil_append]
  exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩

end Bridge.Close
