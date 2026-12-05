/- Nano/Expr/ChkEmit: `emitXs` is the entry check — `emitXs src = .ok o → chkText src o = true`, hence `InSlice o src`. -/
import Nano.Expr.Chk
namespace ExprSpec
open NanoMain ParSpec Proven.Top Proven.Top.Alloc

theorem eraseDups_len_le' {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons]
    have h1 := List.length_filter_le (fun b => !b == a) as
    have h2 := eraseDups_len_le' n (as.filter fun b => !b == a) (by simp at h; omega)
    simp; omega
  | 0, _ :: _, h => by simp at h

theorem nodup_of_eraseDups' {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.length = l.length → l.Nodup
  | _, [], _, _ => List.nodup_nil
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, a :: as, hn, h => by
    rw [List.eraseDups_cons] at h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have h1 := List.length_filter_le (fun b => !b == a) as
    have h2 := eraseDups_len_le' n (as.filter fun b => !b == a) (by simp at hn; omega)
    have hf : (as.filter fun b => !b == a).length = as.length := by omega
    have hall : ∀ b ∈ as, (!b == a) = true := List.length_filter_eq_length_iff.mp hf
    have hfe : as.filter (fun b => !b == a) = as := List.filter_eq_self.mpr hall
    rw [hfe] at h
    refine List.nodup_cons.mpr ⟨fun ha => ?_, nodup_of_eraseDups' n as (by simp at hn; omega) h⟩
    have := hall a ha; simp at this

/-- **`emitXs` runs exactly `chkText`'s steps**: what it accepts passes the slice check -/
theorem emitXs_chk {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    chkText src o = true := by
  unfold emitXs at h
  unfold chkText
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
    rw [if_pos trivial] at h
    have hthrow : ∀ {α : Type} (m : String) (k : Unit → Except String α) (r : α), (throw m >>= k) ≠ Except.ok r :=
      fun _ _ _ e => by cases e
    by_cases hnm : ((o'.map (·.1)).eraseDups.length ≠ (o'.map (·.1)).length ∨ (o'.map (·.1)).any reserved = true)
    · rw [if_pos hnm] at h; exact absurd h (hthrow _ _ _)
    rw [if_neg hnm] at h
    simp only [not_or, Decidable.not_not, Bool.not_eq_true] at hnm
    obtain ⟨hdup, hres⟩ := hnm
    by_cases hfn : namesB o' = true
    rotate_left
    · rw [if_neg hfn] at h; exact absurd h (hthrow _ _ _)
    rw [if_pos hfn] at h
    by_cases hsig : (Option.map (fun d => (d.name, d.params, d.res)) ds[as.length - 1]? == some ([109], [Ps.inp], Sh.ls)) = true
    rotate_left
    · rw [if_neg hsig] at h; exact absurd h (hthrow _ _ _)
    rw [if_pos hsig] at h
    by_cases hdd : (o'.all fun e => ddAllB e.2.2) = true
    rotate_left
    · rw [if_neg hdd] at h; exact absurd h (hthrow _ _ _)
    rw [if_pos hdd] at h
    by_cases hly : LaySpec.layOk src = true
    rotate_left
    · rw [if_neg hly] at h; exact absurd h (hthrow _ _ _)
    rw [if_pos hly] at h
    have ho : o' = o := by cases h; rfl
    subst ho
    have hnd : (o'.map (·.1)).Nodup := nodup_of_eraseDups' _ _ (Nat.le_refl _) hdup
    simp only [h1, h0, h2, hpd, hl, hmd, hn, he, hfn, hsig, decide_eq_true hnd]
    simp
  · simp only [hn, Bool.not_false, ite_true, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    cases h

/-- **`emitXs` accepts only texts with Lean's layout** (`LaySpec.layOk`) -/
theorem emitXs_lay {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    LaySpec.layOk src = true := by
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
    rw [if_pos trivial] at h
    have hthrow : ∀ {α : Type} (m : String) (k : Unit → Except String α) (r : α), (throw m >>= k) ≠ Except.ok r :=
      fun _ _ _ e => by cases e
    by_cases hnm : ((o'.map (·.1)).eraseDups.length ≠ (o'.map (·.1)).length ∨ (o'.map (·.1)).any reserved = true)
    · rw [if_pos hnm] at h; exact absurd h (hthrow _ _ _)
    rw [if_neg hnm] at h
    simp only [not_or, Decidable.not_not, Bool.not_eq_true] at hnm
    obtain ⟨hdup, hres⟩ := hnm
    by_cases hfn : namesB o' = true
    rotate_left
    · rw [if_neg hfn] at h; exact absurd h (hthrow _ _ _)
    rw [if_pos hfn] at h
    by_cases hsig : (Option.map (fun d => (d.name, d.params, d.res)) ds[as.length - 1]? == some ([109], [Ps.inp], Sh.ls)) = true
    rotate_left
    · rw [if_neg hsig] at h; exact absurd h (hthrow _ _ _)
    rw [if_pos hsig] at h
    by_cases hdd : (o'.all fun e => ddAllB e.2.2) = true
    rotate_left
    · rw [if_neg hdd] at h; exact absurd h (hthrow _ _ _)
    rw [if_pos hdd] at h
    by_cases hly : LaySpec.layOk src = true
    rotate_left
    · rw [if_neg hly] at h; exact absurd h (hthrow _ _ _)
    rw [if_pos hly] at h
    exact hly
  · simp only [hn, Bool.not_false, ite_true, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    cases h

theorem emitXs_slice {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) : InSlice o src :=
  chk_sound (emitXs_chk h)

end ExprSpec
