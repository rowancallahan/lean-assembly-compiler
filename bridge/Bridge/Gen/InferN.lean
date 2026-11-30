/- Bridge.Gen.InferN: infer COMPLETENESS for the normal form. If `xsh` gives an emitted term the shape `s`, the
engine's `infer` gives its normal form `N Γ x` the type `trS s` at every large enough fuel. This is the generic
replacement of the per-program `Thm.ok` run (EXPR.md §12). This file holds the fuel / spine kit. -/
import Bridge.Gen.Frag

namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenCases

section
variable {tab : Tab} {eqs : List (Expr × Expr)} {Γ : List Expr}

/-! ## fuel monotonicity -/

mutual
theorem infer_succ : ∀ (k : Nat) (e T : Expr), infer tab eqs Γ k e = some T → infer tab eqs Γ (k + 1) e = some T
  | 0, _, _, h => by simp [infer] at h
  | k + 1, e, T, h => by
    unfold infer at h ⊢
    split at h
    · exact h
    · exact h
    · exact h
    · rename_i hb hs hl
      split at h
      · rename_i n us as hsp
        split at h
        · rename_i hd htn
          split at h
          · rename_i hc
            rw [if_pos ⟨hc.1, chkArgs_succ k _ _ _ _ _ hc.2⟩]; exact h
          · cases h
        · cases h
      · cases h
theorem chkArgs_succ : ∀ (k : Nat) (ps : List Name) (us : List Level) (Ts as done : List Expr),
    chkArgs tab eqs Γ k ps us Ts as done = true → chkArgs tab eqs Γ (k + 1) ps us Ts as done = true
  | 0, _, _, _, _, _, h => by simp [chkArgs] at h
  | _ + 1, _, _, [], [], _, _ => by simp [chkArgs]
  | k + 1, ps, us, T :: Ts, a :: as, done, h => by
    simp only [chkArgs, Bool.and_eq_true] at h ⊢
    refine ⟨?_, chkArgs_succ k ps us Ts as (a :: done) h.2⟩
    have h1 := h.1
    split at h1
    · rename_i Ta hTa
      rw [infer_succ k a Ta hTa]; exact h1
    · cases h1
  | _ + 1, _, _, [], _ :: _, _, h | _ + 1, _, _, _ :: _, [], _, h => by simp [chkArgs] at h
end

theorem infer_mono {k k' : Nat} {e T : Expr} (h : infer tab eqs Γ k e = some T) (hk : k ≤ k') :
    infer tab eqs Γ k' e = some T := by
  induction hk with
  | refl => exact h
  | step _ ih => exact infer_succ _ _ _ ih

theorem chkArgs_mono {k k' : Nat} {ps : List Name} {us : List Level} {Ts as done : List Expr}
    (h : chkArgs tab eqs Γ k ps us Ts as done = true) (hk : k ≤ k') : chkArgs tab eqs Γ k' ps us Ts as done = true := by
  induction hk with
  | refl => exact h
  | step _ ih => exact chkArgs_succ _ _ _ _ _ _ ih

/-! ## "eventually" forms -/

/-- `e` infers `T` at every large fuel -/
def Inf (tab : Tab) (eqs : List (Expr × Expr)) (Γ : List Expr) (e T : Expr) : Prop :=
  ∃ K0, ∀ K, K0 ≤ K → infer tab eqs Γ K e = some T

/-- the argument check passes at every large fuel -/
def Chk (tab : Tab) (eqs : List (Expr × Expr)) (Γ : List Expr) (ps : List Name) (us : List Level)
    (Ts as done : List Expr) : Prop :=
  ∃ K0, ∀ K, K0 ≤ K → chkArgs tab eqs Γ K ps us Ts as done = true

theorem Inf.of {k : Nat} {e T : Expr} (h : infer tab eqs Γ k e = some T) : Inf tab eqs Γ e T :=
  ⟨k, fun _ hK => infer_mono h hK⟩

theorem inf_bvar {i : Nat} {T : Expr} (h : Γ[i]? = some T) : Inf tab eqs Γ (.bvar i) T :=
  .of (k := 1) (by simp [infer, h])

theorem inf_lit {n : Nat} : Inf tab eqs Γ (.lit (.natVal n)) Tiny.natC := .of (k := 1) (by simp [infer])

theorem chk_nil {ps : List Name} {us : List Level} {done : List Expr} : Chk tab eqs Γ ps us [] [] done :=
  ⟨1, fun K hK => by obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩; simp [chkArgs]⟩

theorem chk_cons {ps : List Name} {us : List Level} {T : Expr} {Ts : List Expr} {a : Expr} {as done : List Expr}
    {Ta : Expr} (ha : Inf tab eqs Γ a Ta) (hT : Ta = substB done (inst ps us T))
    (hr : Chk tab eqs Γ ps us Ts as (a :: done)) : Chk tab eqs Γ ps us (T :: Ts) (a :: as) done := by
  obtain ⟨K1, h1⟩ := ha
  obtain ⟨K2, h2⟩ := hr
  refine ⟨K1 + K2 + 1, fun K hK => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  simp only [chkArgs, Bool.and_eq_true]
  refine ⟨?_, h2 j (by omega)⟩
  rw [h1 j (by omega), hT]; simp

/-- an argument that infers a type equal to the expected one only by a type equation -/
theorem chk_cons_eq {ps : List Name} {us : List Level} {T : Expr} {Ts : List Expr} {a : Expr} {as done : List Expr}
    {Ta : Expr} (ha : Inf tab eqs Γ a Ta) (hT : (Ta, substB done (inst ps us T)) ∈ eqs)
    (hr : Chk tab eqs Γ ps us Ts as (a :: done)) : Chk tab eqs Γ ps us (T :: Ts) (a :: as) done := by
  obtain ⟨K1, h1⟩ := ha
  obtain ⟨K2, h2⟩ := hr
  refine ⟨K1 + K2 + 1, fun K hK => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  simp only [chkArgs, Bool.and_eq_true]
  refine ⟨?_, h2 j (by omega)⟩
  rw [h1 j (by omega)]; simp [List.contains_iff_mem, hT]

/-- the argument check in its Bool form (`rfl` decides it on concrete types) -/
theorem chk_consB {ps : List Name} {us : List Level} {T : Expr} {Ts : List Expr} {a : Expr} {as done : List Expr}
    {Ta : Expr} (ha : Inf tab eqs Γ a Ta)
    (hT : (Ta == substB done (inst ps us T) || eqs.contains (Ta, substB done (inst ps us T))) = true)
    (hr : Chk tab eqs Γ ps us Ts as (a :: done)) : Chk tab eqs Γ ps us (T :: Ts) (a :: as) done := by
  obtain ⟨K1, h1⟩ := ha
  obtain ⟨K2, h2⟩ := hr
  refine ⟨K1 + K2 + 1, fun K hK => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  simp only [chkArgs, Bool.and_eq_true]
  refine ⟨?_, h2 j (by omega)⟩
  rw [h1 j (by omega)]; exact hT

theorem spine_appsG : ∀ (bs : List Expr) (g : Expr),
    Engine.spine (Engine.apps g bs) = ((Engine.spine g).1, (Engine.spine g).2 ++ bs)
  | [], g => by simp [Engine.apps]
  | b :: bs, g => by
    show Engine.spine (Engine.apps (.app g b) bs) = _
    rw [spine_appsG bs (.app g b)]; simp [Engine.spine]

theorem spine_appsE (f : Expr) (as : List Expr) (hf : ∀ g a, f ≠ .app g a) :
    Engine.spine (Engine.apps f as) = (f, as) := by
  rw [spine_appsG]
  cases f <;> first | rfl | exact absurd rfl (hf _ _)

/-- **a constant-headed spine** -/
theorem inf_apps {n : Name} {us : List Level} {as : List Expr} {h : Head} {T : Expr} (htab : tab n = some h)
    (hl : us.length = h.ps.length) (hc : Chk tab eqs Γ h.ps us h.Ts as [])
    (hB : substB as.reverse (inst h.ps us h.B) = T) : Inf tab eqs Γ (Engine.apps (.const n us) as) T := by
  obtain ⟨K0, hK⟩ := hc
  refine ⟨K0 + 1, fun K hK' => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  have hsp := spine_appsE (.const n us) as (fun _ _ h => by cases h)
  have hne : ∀ i, Engine.apps (.const n us) as ≠ .bvar i := fun i h => by
    have := congrArg Engine.spine h; rw [hsp] at this; simp [Engine.spine] at this
  have hns : ∀ u, Engine.apps (.const n us) as ≠ .sort u := fun u h => by
    have := congrArg Engine.spine h; rw [hsp] at this; simp [Engine.spine] at this
  have hnl : ∀ m, Engine.apps (.const n us) as ≠ .lit (.natVal m) := fun m h => by
    have := congrArg Engine.spine h; rw [hsp] at this; simp [Engine.spine] at this
  unfold infer
  split
  · rename_i i hi; exact absurd hi (hne i)
  · rename_i u hu; exact absurd hu (hns u)
  · rename_i m hm; exact absurd hm (hnl m)
  · rw [hsp]; simp only [htab]; rw [if_pos ⟨hl, hK j (by omega)⟩, hB]
end

/-! ## the per-node goal -/

/-- the normal form of `x` (at def `d`, position `i`) infers the type of shape `s`, against the fragment table with
program heads `ph` -/
def IH (ph : List (Name × Head)) (d : Name) (i : Nat) (Γ : List Sh) (x : X) (s : Sh) : Prop :=
  Inf (fragTab ph) fragEqs (Γ.map trS) (N d i Γ x) (trS s)

end Bridge.Gen.InferN
