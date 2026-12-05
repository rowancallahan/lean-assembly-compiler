import Spec.ArrCode
namespace Proven
theorem AExec.loop_inv {c : AExp} {b : AStmt} (I Q : AState → Prop) (μ : AState → Nat)
    (hstep : ∀ σ, I σ → c.denote σ.env ≠ 0 → ∃ σ₁, AExec b σ σ₁ ∧ I σ₁ ∧ μ σ₁ < μ σ)
    (hexit : ∀ σ, I σ → c.denote σ.env = 0 → Q σ) : ∀ σ, I σ → ∃ σ', AExec (.loop c b) σ σ' ∧ Q σ' := by
  intro σ
  induction h : μ σ using Nat.strongRecOn generalizing σ with
  | ind n ih =>
    intro hI
    by_cases hc : c.denote σ.env = 0
    · exact ⟨σ, .loopF hc, hexit σ hI hc⟩
    · obtain ⟨σ₁, hb, hI₁, hlt⟩ := hstep σ hI hc
      obtain ⟨σ', hl, hQ⟩ := ih _ (h ▸ hlt) σ₁ rfl hI₁
      exact ⟨σ', .loopT hc hb hl, hQ⟩


/-! ## Small lemmas -/

theorem ult_ne {a b : BitVec 64} : (Op.eval .ult a b ≠ 0) ↔ a.toNat < b.toNat := by
  simp only [Op.eval]; by_cases h : a < b <;> simp [h]
  all_goals simpa [BitVec.lt_def] using h

theorem toNat_inc {a : BitVec 64} {n : Nat} (h : a.toNat < n) (hn : n < 2 ^ 64) : (a + 1).toNat = a.toNat + 1 := by
  have e : (1 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_add, e]; omega

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by simp; omega

theorem setWidth_setWidth8 (x : BitVec 8) : (x.setWidth 64).setWidth 8 = x := by
  apply BitVec.eq_of_toNat_eq; simp

/-! ## (a) sum of bytes -/

def sumBytes (xs : List (BitVec 8)) : BitVec 64 := xs.foldl (fun acc x => acc + x.setWidth 64) 0

theorem sumBytes_take_succ {xs : List (BitVec 8)} {i : Nat} (h : i < xs.length) :
    sumBytes (xs.take (i + 1)) = sumBytes (xs.take i) + xs[i].setWidth 64 := by
  rw [List.take_succ_eq_append_getElem h]; simp only [sumBytes, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `a2 := 0; a3 := 0; while a3 < a1 { a4 := in[a3]; a2 := a2 + a4; a3 := a3 + 1 }` (block 0 = input, base `a0`) -/
def sumProg : AStmt :=
  .seq (.assign 2 (.const 0)) (.seq (.assign 3 (.const 0))
    (.loop (.bin .ult (.var 3) (.var 1))
      (.seq (.load 4 0 (.var 3)) (.seq (.assign 2 (.bin .add (.var 2) (.var 4)))
        (.assign 3 (.bin .add (.var 3) (.const 1)))))))

theorem AExec.assign' {v : Fin 8} {e : AExp} {σ σ' : AState} (h : σ' = ⟨σ.env.set v (e.denote σ.env), σ.heap⟩) :
    AExec (.assign v e) σ σ' := h ▸ .assign

theorem sumProg_exec (σ : AState) (xs : List (BitVec 8)) (hh : σ.heap = [xs])
    (h1 : σ.env 1 = BitVec.ofNat 64 xs.length) (hn : xs.length < 2 ^ 64) :
    ∃ σ', AExec sumProg σ σ' ∧ σ'.heap = [xs] ∧ σ'.env 2 = sumBytes xs := by
  obtain ⟨σ₁, hl, hq⟩ := AExec.loop_inv (c := .bin .ult (.var 3) (.var 1))
    (b := .seq (.load 4 0 (.var 3)) (.seq (.assign 2 (.bin .add (.var 2) (.var 4)))
        (.assign 3 (.bin .add (.var 3) (.const 1)))))
    (fun τ => τ.heap = [xs] ∧ τ.env 1 = BitVec.ofNat 64 xs.length ∧ (τ.env 3).toNat ≤ xs.length ∧
      τ.env 2 = sumBytes (xs.take (τ.env 3).toNat))
    (fun τ => τ.heap = [xs] ∧ τ.env 2 = sumBytes xs)
    (fun τ => xs.length - (τ.env 3).toNat)
    (fun ⟨env, heap⟩ ⟨hh, h1, hle, hs⟩ hc => by
      dsimp only at hh h1 hle hs; subst hh
      simp only [AExp.denote, ult_ne, h1, toNat_ofNat_lt hn] at hc
      refine ⟨_, .seq (.load (by simp) (by simp; exact hc)) (.seq .assign .assign), ?_⟩
      have e3 := toNat_inc hc hn
      refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩
      all_goals simp only [AEnv.set, AExp.denote, Op.eval]
      all_goals simp only [Fin.reduceEq, if_false, if_true]
      · exact h1
      · rw [e3]; omega
      · rw [e3, sumBytes_take_succ hc, hs]; rfl
      · rw [e3]; omega)
    (fun ⟨env, heap⟩ ⟨hh, h1, hle, hs⟩ hc => by
      dsimp only at hh h1 hle hs ⊢
      have : ¬ (env 3).toNat < xs.length := fun hlt =>
        (ult_ne (a := env 3) (b := env 1)).2 (by rw [h1, toNat_ofNat_lt hn]; exact hlt) hc
      refine ⟨hh, ?_⟩
      rw [hs, List.take_of_length_le (by omega)])
    ⟨(σ.env.set 2 0).set 3 0, σ.heap⟩ ⟨hh, by simpa [AEnv.set] using h1, by simp [AEnv.set], by simp [AEnv.set, sumBytes]⟩
  exact ⟨σ₁, .seq (AExec.assign' rfl) (.seq (AExec.assign' rfl) hl), hq⟩

/-! ## (b), (c) `(xs.take n).map f` into the output block -/

/-- `a4 := min a2 a1; a5 := 0; while a5 < a4 { a6 := in[a5]; out[a5] := g; a5 := a5 + 1 }`
(block 0 = input, base `a0`, length `a1`; block 1 = output, base `a3`; `n` in `a2`; `g` reads the byte in `a6`) -/
def mapProg (g : AExp) : AStmt :=
  .seq (.assign 4 (.ite (.bin .ult (.var 2) (.var 1)) (.var 2) (.var 1)))
  (.seq (.assign 5 (.const 0))
   (.loop (.bin .ult (.var 5) (.var 4))
     (.seq (.load 6 0 (.var 5)) (.seq (.store 1 (.var 5) g) (.assign 5 (.bin .add (.var 5) (.const 1)))))))

theorem map_take_set {xs out : List (BitVec 8)} (f : BitVec 8 → BitVec 8) {i : Nat} (hx : i < xs.length)
    (ho : i < out.length) :
    (List.map f (xs.take i) ++ out.drop i).set i (f xs[i]) = List.map f (xs.take (i + 1)) ++ out.drop (i + 1) := by
  have hl : (List.map f (xs.take i)).length = i := by simp; omega
  rw [List.set_append_right _ _ (by rw [hl]; exact Nat.le_refl _), hl, Nat.sub_self, List.drop_eq_getElem_cons ho, List.set_cons_zero,
    List.take_succ_eq_append_getElem hx, List.map_append, List.append_assoc]; rfl

theorem mapProg_exec (g : AExp) (f : BitVec 8 → BitVec 8)
    (hg : ∀ (env : AEnv) (x : BitVec 8), env 6 = x.setWidth 64 → (g.denote env).setWidth 8 = f x)
    (σ : AState) (xs out : List (BitVec 8)) (hh : σ.heap = [xs, out])
    (h1 : σ.env 1 = BitVec.ofNat 64 xs.length) (hn : xs.length < 2 ^ 64)
    (hout : min (σ.env 2).toNat xs.length ≤ out.length) :
    ∃ σ', AExec (mapProg g) σ σ' ∧
      σ'.heap = [xs, (xs.take (σ.env 2).toNat).map f ++ out.drop (min (σ.env 2).toNat xs.length)] := by
  let m := min (σ.env 2).toNat xs.length
  let v4 := (AExp.ite (.bin .ult (.var 2) (.var 1)) (.var 2) (.var 1)).denote σ.env
  have hm : v4.toNat = m := by
    simp only [v4, m, AExp.denote, Op.eval, h1]
    by_cases hlt : σ.env 2 < BitVec.ofNat 64 xs.length
    · rw [if_pos hlt]; simp only [BitVec.lt_def, toNat_ofNat_lt hn] at hlt; simp; omega
    · rw [if_neg hlt]; simp only [BitVec.lt_def, toNat_ofNat_lt hn] at hlt; simp; omega
  obtain ⟨σ₁, hl, hq⟩ := AExec.loop_inv (c := .bin .ult (.var 5) (.var 4))
    (b := .seq (.load 6 0 (.var 5)) (.seq (.store 1 (.var 5) g) (.assign 5 (.bin .add (.var 5) (.const 1)))))
    (fun τ => τ.heap = [xs, (xs.take (τ.env 5).toNat).map f ++ out.drop (τ.env 5).toNat] ∧
      (τ.env 4).toNat = m ∧ (τ.env 5).toNat ≤ m)
    (fun τ => τ.heap = [xs, (xs.take m).map f ++ out.drop m])
    (fun τ => m - (τ.env 5).toNat)
    (fun ⟨env, heap⟩ ⟨hh, h4, hle⟩ hc => by
      dsimp only at hh h4 hle; subst hh
      simp only [AExp.denote, ult_ne, h4] at hc
      have hx : (env 5).toNat < xs.length := by omega
      have ho : (env 5).toNat < out.length := by omega
      have e5 := toNat_inc (show (env 5).toNat < m by omega) (show m < 2 ^ 64 by omega)
      refine ⟨_, .seq (.load (by simp) (by simp; exact hx))
        (.seq (.store (by simp) (by simp [AEnv.set, AExp.denote]; omega)) .assign), ⟨?_, ?_, ?_⟩, ?_⟩
      all_goals simp only [AEnv.set, AExp.denote, Op.eval]
      all_goals simp only [Fin.reduceEq, if_false, if_true]
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.set_cons_succ, List.set_cons_zero]
        rw [hg _ xs[(env 5).toNat] (by simp [AEnv.set]), map_take_set f hx ho, e5]
      · exact h4
      · rw [e5]; omega
      · rw [e5]; omega)
    (fun ⟨env, heap⟩ ⟨hh, h4, hle⟩ hc => by
      dsimp only at hh h4 hle ⊢
      have : ¬ (env 5).toNat < m := fun hlt => (ult_ne (a := env 5) (b := env 4)).2 (by rw [h4]; exact hlt) hc
      rw [hh, show (env 5).toNat = m by omega])
    ⟨(σ.env.set 4 v4).set 5 0, σ.heap⟩ ⟨by simpa [AEnv.set] using hh, by simpa [AEnv.set] using hm, by simp [AEnv.set]⟩
  refine ⟨σ₁, .seq (AExec.assign' rfl) (.seq (AExec.assign' rfl) hl), ?_⟩
  have : xs.take m = xs.take (σ.env 2).toNat := by
    simp only [m]; by_cases hle : (σ.env 2).toNat ≤ xs.length
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (by omega), List.take_of_length_le (Nat.le_refl _),
        List.take_of_length_le (by omega)]
  rw [hq, this]

end Proven
