/- Bridge.Gen.DdAll: every `ite` the front end emits has the emitter's decision term (`emitXs`'s `ddAllB` check),
in the structural form NOK-COMPLETE's `DdAll` reads. -/
import Bridge.Gen.XshProg

namespace Bridge.Gen.DdAll
open ExprSpec ParSpec Bridge.Gen.XshProg

theorem emitXs_dd {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∀ e ∈ o, ddAllB e.2.2 = true := by
  unfold emitXs at h
  rcases h1 : lexAll (src.length + 1) src with _ | ws <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h0 : DsSpec.ds ws with _ | ts <;> rw [h0] at h <;> simp only at h
  · cases h
  rcases h2 : tokens ts with _ | toks <;> rw [h2] at h <;> simp only at h
  · cases h
  rcases hpd : pDefs (8 * toks.length + 8) (toks.length + 1) [] toks with _ | ⟨ds, as⟩ <;> rw [hpd] at h <;>
    simp only at h
  · cases h
  have hm : ∃ dl, ds.getLast? = some dl ∧ isMain dl = true := by
    cases hl : ds.getLast? with
    | none => simp [hl] at h; cases h
    | some dl =>
      cases hmd : isMain dl
      · simp [hl, hmd] at h; cases h
      · exact ⟨dl, rfl, hmd⟩
  obtain ⟨dl, hl, hmd⟩ := hm
  simp only [hl, hmd] at h
  by_cases hn : NumSpec.numOkP as = true
  · simp only [hn, Bool.not_true, Bool.false_eq_true, ite_false] at h
    rcases he : emitAll ds (as.map (·.kind)) (as.map (·.nres)) 0 as (sideLets toks, sideNils toks) with _ | o' <;>
      rw [he] at h <;> simp only at h
    · cases h
    rw [ite_eq_left trivial] at h
    have hthrow : ∀ {α : Type} (m : String) (k : Unit → Except String α) (r : α), (throw m >>= k) ≠ Except.ok r :=
      fun _ _ _ e => by cases e
    by_cases hnm : ((o'.map (·.1)).eraseDups.length ≠ (o'.map (·.1)).length ∨ (o'.map (·.1)).any reserved = true)
    · rw [ite_eq_left hnm] at h; exact absurd h (hthrow _ _ _)
    rw [ite_eq_right hnm] at h
    simp only [not_or, Decidable.not_not, Bool.not_eq_true] at hnm
    obtain ⟨hdup, hres⟩ := hnm
    by_cases hfn : namesB o' = true
    rotate_left
    · rw [ite_eq_right hfn] at h; exact absurd h (hthrow _ _ _)
    rw [ite_eq_left hfn] at h
    by_cases hsig : (Option.map (fun d => (d.name, d.params, d.res)) ds[as.length - 1]? == some ([109], [Ps.inp], Sh.ls)) = true
    rotate_left
    · rw [ite_eq_right hsig] at h; exact absurd h (hthrow _ _ _)
    rw [ite_eq_left hsig] at h
    by_cases hdd : (o'.all fun e => ddAllB e.2.2) = true
    rotate_left
    · rw [ite_eq_right hdd] at h; exact absurd h (hthrow _ _ _)
    rw [ite_eq_left hdd] at h
    by_cases hly : LaySpec.layOk src = true
    rotate_left
    · rw [ite_eq_right hly] at h; exact absurd h (hthrow _ _ _)
    rw [ite_eq_left hly] at h
    have ho : o' = o := by cases h; rfl
    subst ho
    intro e he; exact List.all_eq_true.1 hdd e he
  · simp only [hn, Bool.not_false, ite_true, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    cases h

theorem ddAllB_app {f a : X} (h : ddAllB (.app f a) = true) : ddAllB f = true ∧ ddAllB a = true := by
  unfold ddAllB at h
  split at h
  · rename_i T c dd t _ heq
    cases heq
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨-, hT⟩, hc⟩, hdd⟩, ht⟩, hf⟩ := h
    refine ⟨?_, hf⟩
    simp only [ddAllB, hT, hc, hdd, ht, Bool.and_self]
  · rename_i heq; injection heq with e1 e2; subst e1 e2; simpa using h
  all_goals simp_all

theorem ddAllB_lt {nd : Bool} {t v b : X} (h : ddAllB (.lt nd t v b) = true) : ddAllB v = true ∧ ddAllB b = true := by
  simpa [ddAllB] using h

theorem ddAllB_lam {t b : X} (h : ddAllB (.lam t b) = true) : ddAllB b = true := by
  simpa [ddAllB] using h

theorem ddAllB_ite {ls : List Nat} {T c dd t f : X} (h : ddAllB (apps (.c "ite" ls) [T, c, dd, t, f]) = true) :
    ddShapeB c dd = true := by
  simp only [apps, List.foldl, ddAllB, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

/-- `DdShape` (NOK-COMPLETE) from the check -/
theorem ddShape_of {c dd : X} (h : ddShapeB c dd = true) :
    (∃ ls T I a b dn, (dn = "UInt64.decLt" ∨ dn = "Nat.decLt") ∧ c = apps (.c "LT.lt" ls) [T, I, a, b] ∧
      dd = apps (.c dn []) [a.dropHead, b.dropHead]) ∨
    (∃ ls Bo q tt, c = apps (.c "Eq" ls) [Bo, q, tt] ∧ dd = apps (.c "instDecidableEqBool" []) [q, tt]) := by
  unfold ddShapeB at h
  split at h
  · rename_i ls T I a b dn a' b'
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hdn, ha⟩, hb⟩ := h
    exact Or.inl ⟨ls, T, I, a, b, dn, hdn, rfl, by rw [ha, hb]; rfl⟩
  · rename_i ls Bo q tt q' tt'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hq, ht⟩ := h
    exact Or.inr ⟨ls, Bo, q, tt, rfl, by rw [hq, ht]; rfl⟩
  · cases h

end Bridge.Gen.DdAll
