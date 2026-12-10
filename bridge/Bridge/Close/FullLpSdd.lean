/- Bridge.Close.FullLpSdd: `lpCtx_dd`: `NokC.DdAll` of a loop's zero and succ arms (`hddz`, `hdds` of `lpParts_ctx`). -/
import Bridge.Close.FullLpT
import Bridge.Gen.DdAll

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

namespace LpSdd

theorem renX_lift (D : List String) : ∀ (x : X) (d k : Nat), renX D (X.lift d k x) = X.lift d k (renX D x)
  | .bv i, d, k => by simp [renX, X.lift]
  | .nat n, d, k => by simp [renX, X.lift]
  | .c n ls, d, k => by simp [renX, X.lift]
  | .app f a, d, k => by simp [renX, X.lift, renX_lift D f, renX_lift D a]
  | .lam t b, d, k => by simp [renX, X.lift, renX_lift D t, renX_lift D b]
  | .pi t b, d, k => by simp [renX, X.lift, renX_lift D t, renX_lift D b]
  | .lt nd t v b, d, k => by simp [renX, X.lift, renX_lift D t, renX_lift D v, renX_lift D b]

theorem renX_inst (D : List String) (v : X) : ∀ (x : X) (k : Nat), renX D (X.inst v k x) = X.inst (renX D v) k (renX D x)
  | .bv i, k => by
    simp only [X.inst, renX]
    split <;> simp [renX, renX_lift]
  | .nat n, k => by simp [renX, X.inst]
  | .c n ls, k => by simp [renX, X.inst]
  | .app f a, k => by simp [renX, X.inst, renX_inst D v f, renX_inst D v a]
  | .lam t b, k => by simp [renX, X.inst, renX_inst D v t, renX_inst D v b]
  | .pi t b, k => by simp [renX, X.inst, renX_inst D v t, renX_inst D v b]
  | .lt nd t w b, k => by simp [renX, X.inst, renX_inst D v t, renX_inst D v w, renX_inst D v b]

theorem renX_uses (D : List String) : ∀ (x : X) (k : Nat), (renX D x).uses k = x.uses k
  | .bv i, k => by simp [renX]
  | .nat n, k => by simp [renX, X.uses]
  | .c n ls, k => by simp [renX, X.uses]
  | .app f a, k => by simp [renX, X.uses, renX_uses D f, renX_uses D a]
  | .lam t b, k => by simp [renX, X.uses, renX_uses D t, renX_uses D b]
  | .pi t b, k => by simp [renX, X.uses, renX_uses D t, renX_uses D b]
  | .lt nd t v b, k => by simp [renX, X.uses, renX_uses D t, renX_uses D v, renX_uses D b]

theorem renX_dropHead (D : List String) : ∀ x : X, renX D x.dropHead = (renX D x).dropHead
  | .bv i => by simp [renX, X.dropHead]
  | .nat n => by simp [renX, X.dropHead]
  | .c n ls => by simp [renX, X.dropHead]
  | .app f a => by simp [renX, X.dropHead]
  | .lam t b => by simp [renX, X.dropHead]
  | .pi t b => by simp [renX, X.dropHead]
  | .lt nd t v b => by
    simp only [renX, X.dropHead, renX_uses]
    split
    · simp [renX]
    · rw [renX_inst]; simp [renX, renX_dropHead D b]

theorem sub_ddAllB {y x : X} (h : NokC.Sub y x) : ddAllB x = true → ddAllB y = true := by
  induction h with
  | refl => exact id
  | appL _ ih => exact fun hx => ih (Bridge.Gen.DdAll.ddAllB_app hx).1
  | appR _ ih => exact fun hx => ih (Bridge.Gen.DdAll.ddAllB_app hx).2
  | ltV _ ih => exact fun hx => ih (Bridge.Gen.DdAll.ddAllB_lt hx).1
  | ltB _ ih => exact fun hx => ih (Bridge.Gen.DdAll.ddAllB_lt hx).2
  | lamB _ ih => exact fun hx => ih (Bridge.Gen.DdAll.ddAllB_lam hx)

/-- `ddAllB` gives `DdAll` -/
theorem ddAll_of {x : X} (h : ddAllB x = true) : NokC.DdAll x := by
  intro ls T c dd t f hs
  have := Bridge.Gen.DdAll.ddAllB_ite (sub_ddAllB hs h)
  rcases Bridge.Gen.DdAll.ddShape_of this with ⟨ls, T, I, a, b, dn, h1, h2, h3⟩ | ⟨ls, Bo, q, tt, h1, h2⟩
  · exact Or.inl ⟨ls, T, I, a, b, dn, h1, h2, h3⟩
  · exact Or.inr ⟨ls, Bo, q, tt, h1, h2⟩

theorem sub_renX (D : List String) {y x' : X} (h : NokC.Sub y x') : ∀ x, x' = renX D x → ∃ y', NokC.Sub y' x ∧ y = renX D y' := by
  induction h with
  | refl => exact fun x hx => ⟨x, .refl _, hx⟩
  | appL _ ih =>
    intro x hx
    cases x <;> simp only [renX] at hx <;> try (cases hx; done)
    rename_i f a
    injection hx with h1 h2
    obtain ⟨y', hy', e⟩ := ih f h1
    exact ⟨y', .appL hy', e⟩
  | appR _ ih =>
    intro x hx
    cases x <;> simp only [renX] at hx <;> try (cases hx; done)
    rename_i f a
    injection hx with h1 h2
    obtain ⟨y', hy', e⟩ := ih a h2
    exact ⟨y', .appR hy', e⟩
  | ltV _ ih =>
    intro x hx
    cases x <;> simp only [renX] at hx <;> try (cases hx; done)
    rename_i nd t v b
    injection hx with h1 h2 h3 h4
    obtain ⟨y', hy', e⟩ := ih v h3
    exact ⟨y', .ltV hy', e⟩
  | ltB _ ih =>
    intro x hx
    cases x <;> simp only [renX] at hx <;> try (cases hx; done)
    rename_i nd t v b
    injection hx with h1 h2 h3 h4
    obtain ⟨y', hy', e⟩ := ih b h4
    exact ⟨y', .ltB hy', e⟩
  | lamB _ ih =>
    intro x hx
    cases x <;> simp only [renX] at hx <;> try (cases hx; done)
    rename_i t b
    injection hx with h1 h2
    obtain ⟨y', hy', e⟩ := ih b h2
    exact ⟨y', .lamB hy', e⟩

theorem renX_eq_app {D : List String} {x a b : X} (h : renX D x = .app a b) :
    ∃ a' b', x = .app a' b' ∧ renX D a' = a ∧ renX D b' = b := by
  cases x <;> simp only [renX] at h <;> try (cases h; done)
  rename_i f g
  injection h with h1 h2
  exact ⟨f, g, rfl, h1, h2⟩

theorem renX_eq_c {D : List String} {x : X} {n : String} {ls : List Nat} (h : renX D x = .c n ls) :
    ∃ n', x = .c n' ls ∧ renN D n' = n := by
  cases x <;> simp only [renX] at h <;> try (cases h; done)
  rename_i n' ls'
  injection h with h1 h2
  exact ⟨n', by rw [h2], h1⟩

theorem renN_ite {D : List String} {n : String} (h : renN D n = "ite") : n = "ite" := by
  unfold renN at h
  split at h
  · exfalso
    have := congrArg String.toList h
    simp at this
  · exact h

theorem ddAll_ren {D : List String} (hD : ∀ n, reserved n = true → renN D n = n) {x : X} (h : NokC.DdAll x) :
    NokC.DdAll (renX D x) := by
  intro ls T c dd t f hs
  obtain ⟨y', hy', e⟩ := sub_renX D hs x rfl
  obtain ⟨a1, f', h1, h1a, h1f⟩ := renX_eq_app e.symm
  obtain ⟨a2, t', h2, h2a, h2f⟩ := renX_eq_app h1a
  obtain ⟨a3, dd', h3, h3a, h3f⟩ := renX_eq_app h2a
  obtain ⟨a4, c', h4, h4a, h4f⟩ := renX_eq_app h3a
  obtain ⟨g, T', h5, h5a, h5f⟩ := renX_eq_app h4a
  obtain ⟨n', h6, h6a⟩ := renX_eq_c h5a
  have hn := renN_ite h6a
  subst hn
  subst h1 h2 h3 h4 h5 h6
  have hsh := h ls T' c' dd' t' f' hy'
  subst h1f h2f h3f h4f h5f
  have r1 := hD "LT.lt" (by decide)
  have r2 := hD "UInt64.decLt" (by decide)
  have r3 := hD "Nat.decLt" (by decide)
  have r4 := hD "Eq" (by decide)
  have r5 := hD "instDecidableEqBool" (by decide)
  rcases hsh with ⟨ls', T1, I, a, b, dn, hdn, hc, hd⟩ | ⟨ls', Bo, q, tt, hc, hd⟩
  · subst hc hd
    refine Or.inl ⟨ls', renX D T1, renX D I, renX D a, renX D b, dn, hdn, ?_, ?_⟩
    · simp [ExprSpec.apps, renX, r1]
    · rcases hdn with rfl | rfl <;>
        simp [ExprSpec.apps, renX, renX_dropHead, r2, r3]
  · subst hc hd
    refine Or.inr ⟨ls', renX D Bo, renX D q, renX D tt, ?_, ?_⟩
    · simp [ExprSpec.apps, renX, r4]
    · simp [ExprSpec.apps, renX, r5]

theorem strip_sub : ∀ (k : Nat) {x r : X}, strip k x = some r → ∀ y, NokC.Sub y r → NokC.Sub y x
  | 0, x, r, h, y, hy => by
    simp only [strip, Option.some.injEq] at h; subst h; exact hy
  | k + 1, .lam _ b, r, h, y, hy => .lamB (strip_sub k h y hy)
  | _ + 1, .bv _, _, h, _, _ => by simp [strip] at h
  | _ + 1, .c _ _, _, h, _, _ => by simp [strip] at h
  | _ + 1, .app _ _, _, h, _, _ => by simp [strip] at h
  | _ + 1, .pi _ _, _, h, _, _ => by simp [strip] at h
  | _ + 1, .lt _ _ _ _, _, h, _, _ => by simp [strip] at h
  | _ + 1, .nat _, _, h, _, _ => by simp [strip] at h

end LpSdd

theorem lpCtx_dd {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    NokC.DdAll z ∧ NokC.DdAll s := by
  obtain ⟨src, hsrc⟩ := hc.emit
  obtain ⟨-, hres⟩ := Gen.ProgAll.emitXs_names hsrc
  have hdd := Bridge.Gen.DdAll.emitXs_dd hsrc
  obtain ⟨⟨n, ty, v⟩, hm, he⟩ := List.mem_map.mp hc.mem
  have hev : e.2.2 = renX (renDom o) v := by rw [← he]
  have hD : ∀ m, reserved m = true → renN (renDom o) m = m := by
    intro m hm'
    apply renN_of_not
    cases hcn : (renDom o).contains m
    · rfl
    · exfalso
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.contains_iff_mem.mp hcn)).1
      have := hres e' he'
      rw [hm'] at this; cases this
  have h1 : NokC.DdAll (renX (renDom o) v) := LpSdd.ddAll_ren hD (LpSdd.ddAll_of (hdd _ hm))
  have hb := hc.body
  rw [hev] at hb
  have h2 : NokC.DdAll (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T0 s]) :=
    h1.sub fun y hy => LpSdd.strip_sub _ hb y hy
  exact ⟨h2.arg (by simp), (h2.arg (a := .lam T0 s) (by simp)).sub fun y hy => .lamB hy⟩

end Bridge.Close
