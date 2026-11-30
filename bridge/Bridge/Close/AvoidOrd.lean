/- Bridge.Close.AvoidOrd (PROGCK-ALT-C): the positional part of the avoidance. A normal form at position `q`
mentions only aux names at positions `≥ q` (`avoidC_N_from`). So the records of an aux def at a position `< q`
(its def and its `.eq`) avoid it (`rec_avoid`). -/
import Bridge.Close.Avoid
import Bridge.GenNames

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- no aux name of `d` at a position `≥ j` is in `L` -/
def AuxFrom (L : Name → Bool) (d : Name) (j : Nat) : Prop :=
  ∀ p, j ≤ p → L (kname d p) = false ∧ ∀ t, L (kbname d p t) = false

section
variable {L : Name → Bool}

theorem avoidX_mono {L' : Name → Bool} (h : ∀ n, L n = true → L' n = true) :
    ∀ {x : X}, avoidX L' x = true → avoidX L x = true
  | .c n _, hx => by
    simp only [avoidX, Bool.not_eq_true'] at hx ⊢
    cases hn : L (trName n)
    · rfl
    · rw [h _ hn] at hx; cases hx
  | .app f a, hx | .lam f a, hx | .pi f a, hx => by
    simp only [avoidX, Bool.and_eq_true] at hx ⊢; exact ⟨avoidX_mono h hx.1, avoidX_mono h hx.2⟩
  | .lt _ t v b, hx => by
    simp only [avoidX, Bool.and_eq_true] at hx ⊢
    exact ⟨⟨avoidX_mono h hx.1.1, avoidX_mono h hx.1.2⟩, avoidX_mono h hx.2⟩
  | .bv _, _ | .nat _, _ => rfl

theorem avoidC_N_from (hF : FixOff L) {d : Name} {j : Nat} (hA : AuxFrom L d j) :
    ∀ (i : Nat) (Γ : List Sh) (x : X), j ≤ i → avoidX L x = true → avoidC L (N d i Γ x) = true := by
  intro i Γ x hji hx
  induction i, Γ, x using N.induct with
  | case1 | case3 => rfl
  | case2 n ls => simpa [N, avoidX, avoidC] using hx
  | case4 t b | case5 t b =>
    simp only [avoidX, Bool.and_eq_true] at hx
    simp [N, avoidC, avoidC_tr hx.1, avoidC_tr hx.2]
  | case6 i Γ nd t v b ih =>
    simp only [avoidX, Bool.and_eq_true] at hx
    simp only [N]
    refine avoidC_apps_of (by simp [avoidC, (hA i hji).1]) fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact avoidC_bvarsE _ a ha
    · simp only [List.mem_singleton] at ha; subst ha; exact ih (by omega) hx.1.2
  | case7 i Γ ls A B Mo v T1 T2 body ih =>
    simp only [avoidX, Bool.and_eq_true] at hx
    simp only [N]
    refine avoidC_apps_of (by simp [avoidC, (hA i hji).1]) fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact avoidC_bvarsE _ a ha
    · simp only [List.mem_singleton] at ha; subst ha; exact ih (by omega) (by simp_all)
  | case8 i Γ ls T c dd t f ihc ihd =>
    simp only [avoidX, Bool.and_eq_true] at hx
    have hc := ihc (by omega) (by simp_all)
    have hd := ihd (by omega) (by simp_all)
    simp only [N]
    refine avoidC_apps_of (by simpa [avoidC] using hF "ite" (by simp [fixS])) fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact avoidC_tr (by simp_all)
    · exact hc
    · exact avoidC_decOf hF hc hd
    · exact avoidC_apps_of (by simp [avoidC, ((hA i hji).2 true)]) (avoidC_bvarsE _)
    · exact avoidC_apps_of (by simp [avoidC, ((hA i hji).2 false)]) (avoidC_bvarsE _)
  | case9 i Γ f a _ _ ihf iha =>
    simp only [avoidX, Bool.and_eq_true] at hx
    simp [N, avoidC, ihf (by omega) hx.1, iha (by omega) hx.2]

end

/-! ## an aux record avoids the normal forms at later positions -/

/-- a name of aux shape (an aux def or its equation) -/
def auxLike (n : Name) : Bool := isAuxName n || (auxNameOf? n).isSome

theorem toString_ne_eq (p : Nat) : toString p ≠ "eq" := fun h => by
  have h2 := congrArg String.toList h
  have hm : 'e' ∈ Nat.toDigits 10 p := by
    simp [toString, Nat.repr] at h2
    rw [h2]; simp
  exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm) (by decide)

theorem fixS_auxLike : fixS.all (fun s => !auxLike (trName s)) = true := by decide +kernel

/-- the names of an aux equation's record pair: its aux def and the equation -/
def recL (t : Thm) (n : Name) : Bool := n == t.n || some n == auxNameOf? t.n

theorem auxNameOf_some {n a : Name} (h : auxNameOf? n = some a) : n = a.str "eq" ∧ isAuxName a = true := by
  unfold auxNameOf? at h
  split at h
  · rename_i m
    split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h
  · cases h

theorem isAt_auxName {d : Name} {j : Nat} {a : Name} (h : IsAt d j a) : isAuxName a = true := by
  rcases h with rfl | rfl | rfl <;> simp [isAuxName, kname, kbname]

/-- **the pair avoidance**: the records of an aux equation `t'` whose aux def is at a position `< q` avoid a normal
form at `q` of a term with no aux-shaped constants -/
theorem rec_avoid {d : Name} {t' : Thm} {a : Name} (ha : auxNameOf? t'.n = some a) {j q : Nat} (hj : IsAt d j a)
    (hjq : j < q) {Γ : List Sh} {y : X} (hy : avoidX auxLike y = true) :
    avoidC (recL t') (N d q Γ y) = true := by
  obtain ⟨hn, -⟩ := auxNameOf_some ha
  have hL : ∀ n, recL t' n = true → n = a ∨ n = a.str "eq" := fun n h => by
    simp only [recL, Bool.or_eq_true, beq_iff_eq, ha, Option.some.injEq] at h
    rcases h with h | h
    · exact .inr (h.trans hn)
    · exact .inl h
  refine avoidC_N_from (j := q) (fun s hs => ?_) (fun p hp => ?_) q Γ y (Nat.le_refl _)
    (avoidX_mono (fun n h => ?_) hy)
  · cases hr : recL t' (trName s)
    · rfl
    · exfalso
      have hs' := List.all_eq_true.mp fixS_auxLike s hs
      rcases hL _ hr with e | e <;> rw [e] at hs'
      · simp [auxLike, isAt_auxName hj] at hs'
      · simp [auxLike, auxNameOf?, isAt_auxName hj] at hs'
  · have hne : ∀ m, IsAt d p m → recL t' m = false := fun m hm => by
      cases hr : recL t' m
      · rfl
      · exfalso
        rcases hL m hr with rfl | rfl
        · exact absurd (isAt_inj hj hm) (by omega)
        · rcases hm with h | h | h <;> simp [kname, kbname] at h <;> exact toString_ne_eq p h.2.symm
    exact ⟨hne _ (isAt_kname d p), fun t => hne _ (isAt_kbname d p t)⟩
  · rcases hL n h with rfl | rfl
    · simp [auxLike, isAt_auxName hj]
    · simp [auxLike, auxNameOf?, isAt_auxName hj]

end Bridge.Close
