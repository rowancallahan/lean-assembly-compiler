/- Bridge.Close.AvoidShape (PROGCK-ALT-C): the records `thmRK` makes of the aux equations of `auxEqs` have
prelude-only types and witnesses, and carry the equation's right side and names. -/
import Bridge.Close.Avoid
import Bridge.GenNames

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- the shape part of a record's avoidance -/
def ShapeAv (L : Name → Bool) : RK → Prop
  | .aux t _ _ => (∀ T ∈ t.Ts, avoidC L T = true) ∧ avoidC L t.S = true
  | .cs envTs A B S _ a0 b0 _ _ _ => (∀ T ∈ envTs ++ [A, B], avoidC L T = true) ∧
      avoidC L a0 = true ∧ avoidC L b0 = true ∧ avoidC L S = true
  | _ => True

/-- the right side of an aux/cases record -/
def RK.rhs? : RK → Option Expr
  | .aux t _ _ => some t.rhs
  | .cs _ _ _ _ rhs _ _ _ _ _ => some rhs
  | _ => none


theorem shOfE_trS : ∀ s : Sh, shOfE (trS s) = some s := by
  intro s
  induction s with
  | uw => decide +kernel
  | nt => decide +kernel
  | ls => decide +kernel
  | bf => decide +kernel
  | p a b iha ihb =>
    simp only [trS, shTy] at *
    have : trName "Prod" = Real.NanoDen.nm "Prod" := by decide +kernel
    simp [ExprSpec.apps, Real.tr, shOfE, this, iha, ihb]

theorem avoidC_inhS_close : ∀ s : Sh, avoidC closeName (inhS s) = true := by
  intro s
  induction s with
  | uw => decide +kernel
  | nt => decide +kernel
  | ls => decide +kernel
  | bf => decide +kernel
  | p a b iha ihb =>
    have hF : FixOff closeName := fixOff_of (fun _ h => h)
    have hm : closeName (Real.NanoDen.nm2 "Prod" "mk") = false := by decide +kernel
    simp [inhS, mkTe, Engine.apps, avoidC, hm, iha, ihb, avoidC_trS hF]

theorem avoidC_inhE {L : Name → Bool} (hN : NoPre L) (s : Sh) : avoidC L (inhE (trS s)) = true := by
  rw [inhE, shOfE_trS]
  exact avoidC_mono hN (avoidC_inhS_close s)

private theorem lastArg_apps_bvar : ∀ (l : List Expr) (f : Expr), (∀ a ∈ l, ∃ i, a = .bvar i) →
    (Gen.lastArg f = none ∨ ∃ i, Gen.lastArg f = some (.bvar i)) →
    (Gen.lastArg (Engine.apps f l) = none ∨ ∃ i, Gen.lastArg (Engine.apps f l) = some (.bvar i))
  | [], _, _, h => h
  | a :: l, f, h, _ => by
    obtain ⟨i, rfl⟩ := h a (by simp)
    exact lastArg_apps_bvar l (.app f (.bvar i)) (fun x hx => h x (List.mem_cons_of_mem _ hx)) (Or.inr ⟨i, rfl⟩)

private theorem bvarsE_bvar : ∀ n, ∀ a ∈ bvarsE n, ∃ i, a = .bvar i
  | 0, a, h => by simp [bvarsE] at h
  | n + 1, a, h => by
    simp only [bvarsE, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, rfl⟩
    · exact bvarsE_bvar n a h

private theorem lastArg_apps_append (f : Expr) (l : List Expr) (x : Expr) :
    Gen.lastArg (Engine.apps f (l ++ [x])) = some x := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => exact ih (.app f a)

private theorem thmRK_auxThm {L : Name → Bool} (hN : NoPre L) (name : Name) (Ts : List Sh) (S : Sh) (rhs : Expr)
    (r : RK) (h : thmRK (auxThm name Ts S rhs) = some r) : ShapeAv L r := by
  have hF := fixOff_of hN
  have key : (Gen.lastArg (auxThm name Ts S rhs).lhs).bind Gen.pmkArgs? = none := by
    show (Gen.lastArg (Engine.apps (.const name []) (bvarsE Ts.length))).bind Gen.pmkArgs? = none
    rcases lastArg_apps_bvar (bvarsE Ts.length) (.const name []) (bvarsE_bvar _) (Or.inl rfl) with h | ⟨i, h⟩ <;>
      simp [h, Gen.pmkArgs?]
  simp only [thmRK, key] at h
  split at h
  · cases h
  · cases h
    refine ⟨fun T hT => ?_, avoidC_trS hF S⟩
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hT)
    exact avoidC_trS hF s

private theorem thmRK_casesThm {L : Name → Bool} (hN : NoPre L) (name : Name) (Γ : List Sh) (l r S : Sh) (rhs : Expr)
    (rk : RK) (h : thmRK (casesThm name Γ l r S rhs) = some rk) : ShapeAv L rk := by
  have hF := fixOff_of hN
  have key : (Gen.lastArg (casesThm name Γ l r S rhs).lhs).bind Gen.pmkArgs? = some (trS l, trS r) := by
    show (Gen.lastArg (Engine.apps (.const name []) (bvarsE2 Γ.length ++ [pmkC l r (.bvar 1) (.bvar 0)]))).bind
      Gen.pmkArgs? = _
    rw [lastArg_apps_append]
    rfl
  simp only [thmRK, key] at h
  split at h
  · cases h
  · cases h
    refine ⟨fun T hT => ?_, avoidC_inhE hN l, avoidC_inhE hN r, avoidC_trS hF S⟩
    rcases List.mem_append.1 hT with m | m
    · have m' := List.mem_of_mem_take m
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 m')
      exact avoidC_trS hF s
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact avoidC_trS hF l
      · exact avoidC_trS hF r

private theorem thmRK_iteThms {L : Name → Bool} (s : Sh) : ∀ t ∈ iteThms s, ∀ r, thmRK t = some r → ShapeAv L r := by
  intro t ht r hr
  exfalso
  have : Gen.auxName? t.n = none := by
    simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact auxName_str (shN_ne_eq s)
  simp [thmRK, this] at hr

/-- a record `thmRK` makes is an aux or cases record with the equation's right side, and its names are the aux def
and the equation -/
theorem thmRK_form {t : Thm} {r : RK} (h : thmRK t = some r) :
    ∃ k, auxNameOf? t.n = some k ∧ r.rhs? = some t.rhs ∧ gNames r.toG = [k, t.n] := by
  unfold thmRK at h
  split at h
  · cases h
  · rename_i k hk
    refine ⟨k, hk, ?_⟩
    split at h
    · cases h; simp [RK.rhs?, RK.toG, gNames, Ent.name]
    · cases h; simp [RK.rhs?, RK.toG, gNames, Ent.name]

/-- the shapes of the records of the aux equations of `auxEqs` are prelude-only -/
theorem thmRK_shapes {L : Name → Bool} (hN : NoPre L) (sig : String → Option (List Sh × Sh)) (k : Nat) (d : Name) :
    ∀ (i : Nat) (Γ : List Sh) (x : X), ∀ t ∈ auxEqs sig k d i Γ x, ∀ r, thmRK t = some r → ShapeAv L r := by
  intro i Γ x
  induction i, Γ, x using auxEqs.induct with
  | case1 i Γ nd t v b ihv ihb =>
    intro u hu r hr
    simp only [auxEqs] at hu
    split at hu
    · rename_i sv hv
      split at hu
      · rename_i sb hb
        rcases List.mem_append.1 hu with m | m
        · exact ihv u m r hr
        · rcases List.mem_cons.1 m with rfl | m
          · exact thmRK_auxThm hN _ _ _ _ r hr
          · exact ihb sv u m r hr
      · simp only [List.append_nil] at hu
        exact ihv u hu r hr
    · simp only [List.append_nil] at hu
      exact ihv u hu r hr
  | case2 i Γ ls A B Mo v T1 T2 body ihv ihb =>
    intro u hu r hr
    simp only [auxEqs] at hu
    split at hu
    · rename_i l r' hv
      split at hu
      · rename_i sb hb
        rcases List.mem_append.1 hu with m | m
        · exact ihv u m r hr
        · rcases List.mem_cons.1 m with rfl | m
          · exact thmRK_casesThm hN _ _ _ _ _ _ r hr
          · exact ihb l r' u m r hr
      · simp only [List.append_nil] at hu
        exact ihv u hu r hr
    · simp only [List.append_nil] at hu
      exact ihv u hu r hr
  | case3 i Γ ls T c dd t f ihc iht ihf =>
    intro u hu r hr
    simp only [auxEqs] at hu
    split at hu
    · rename_i s hs
      rcases List.mem_append.1 hu with m | m
      · exact ihc u m r hr
      rcases List.mem_cons.1 m with rfl | m
      · exact thmRK_auxThm hN _ _ _ _ r hr
      rcases List.mem_cons.1 m with rfl | m
      · exact thmRK_auxThm hN _ _ _ _ r hr
      rcases List.mem_append.1 m with m | m
      · rcases List.mem_append.1 m with m | m
        · exact thmRK_iteThms s u m r hr
        · exact iht u m r hr
      · exact ihf u m r hr
    · simp only [List.append_nil] at hu
      exact ihc u hu r hr
  | case4 i Γ f a h1 h2 ihf iha =>
    intro u hu r hr
    rw [auxEqs.eq_4 _ _ _ _ _ _ _ h1 h2] at hu
    rcases List.mem_append.1 hu with m | m
    · exact ihf u m r hr
    · exact iha u m r hr
  | case5 t i Γ h1 h2 h3 h4 =>
    intro u hu r hr
    simp [auxEqs] at hu

end Bridge.Close
