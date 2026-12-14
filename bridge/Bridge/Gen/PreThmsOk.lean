import Bridge.Gen.ThmOk

namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine Bridge.Gen

section
variable {tab tab' : Tab} {eqs : List (Expr × Expr)} {Γ : List Expr}

mutual
theorem infer_tab_mono (hm : ∀ n hd, tab n = some hd → tab' n = some hd) :
    ∀ (k : Nat) (e T : Expr), infer tab eqs Γ k e = some T → infer tab' eqs Γ k e = some T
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
            rw [hm _ _ htn]; dsimp only
            have hc' : us.length = hd.ps.length ∧ chkArgs tab' eqs Γ k hd.ps us hd.Ts as [] = true :=
              And.intro hc.1 (chkArgs_tab_mono hm k _ _ _ _ _ hc.2)
            simp only [hc']; exact h
          · cases h
        · cases h
      · cases h
theorem chkArgs_tab_mono (hm : ∀ n hd, tab n = some hd → tab' n = some hd) :
    ∀ (k : Nat) (ps : List Name) (us : List Level) (Ts as done : List Expr),
    chkArgs tab eqs Γ k ps us Ts as done = true → chkArgs tab' eqs Γ k ps us Ts as done = true
  | 0, _, _, _, _, _, h => by simp [chkArgs] at h
  | _ + 1, _, _, [], [], _, _ => by simp [chkArgs]
  | k + 1, ps, us, T :: Ts, a :: as, done, h => by
    simp only [chkArgs, Bool.and_eq_true] at h ⊢
    refine ⟨?_, chkArgs_tab_mono hm k ps us Ts as (a :: done) h.2⟩
    have h1 := h.1
    split at h1
    · rename_i Ta hTa
      rw [infer_tab_mono hm k a Ta hTa]; exact h1
    · cases h1
  | _ + 1, _, _, [], _ :: _, _, h | _ + 1, _, _, _ :: _, [], _, h => by simp [chkArgs] at h
end

theorem thmOk_tab_mono (hm : ∀ n hd, tab n = some hd → tab' n = some hd) {t : Thm} {k : Nat}
    (h : t.ok tab eqs k = true) : t.ok tab' eqs k = true := by
  have key : ∀ Γ' e S, tyOk tab eqs Γ' k e S = true → tyOk tab' eqs Γ' k e S = true := by
    intro Γ' e S h
    unfold tyOk at h ⊢
    split at h
    · rename_i T hT; rw [infer_tab_mono hm k _ _ hT]; exact h
    · cases h
  simp only [Thm.ok, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  exact ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, key _ _ _ e⟩, key _ _ _ f⟩, key _ _ _ g⟩

theorem thmOk_fuel_mono {t : Thm} {k k' : Nat} (hk : k ≤ k') (h : t.ok tab eqs k = true) : t.ok tab eqs k' = true := by
  have key : ∀ Γ' e S, tyOk tab eqs Γ' k e S = true → tyOk tab eqs Γ' k' e S = true := by
    intro Γ' e S h
    unfold tyOk at h ⊢
    split at h
    · rename_i T hT; rw [infer_mono hT hk]; exact h
    · cases h
  simp only [Thm.ok, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  exact ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, key _ _ _ e⟩, key _ _ _ f⟩, key _ _ _ g⟩
end

theorem fragTab_mono (ph : List (Name × Head)) : ∀ n hd, fragTab [] n = some hd → fragTab ph n = some hd := by
  intro n hd h
  simp only [fragTab, fragTabL, List.append_nil] at h ⊢
  exact lookup_append_some _ h

set_option maxRecDepth 100000 in
theorem thmsAll_check : GenTabs.thmsAll.all (fun t => t.ok (fragTab []) fragEqs 1000) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem thmsAll_names : GenTabs.thmsAll.all (fun t => match t.n with | .str n "eq" => !GenIte.isKb n | _ => true) = true := by
  decide +kernel

theorem thmsAll_ok (ph : List (Name × Head)) : ∀ t ∈ GenTabs.thmsAll, ThmE ph t := by
  intro t ht
  refine ⟨1000, fun K hK => ?_⟩
  have h1 := List.all_eq_true.1 thmsAll_check t ht
  exact thmOk_tab_mono (fragTab_mono ph) (thmOk_fuel_mono hK h1)

theorem thmsAll_kb (tab : Tab) : Gen.kbOkB tab GenTabs.thmsAll = true := by
  unfold Gen.kbOkB
  have := thmsAll_names
  rw [List.all_eq_true] at this ⊢
  intro t ht
  have h := this t ht
  revert h
  split
  · intro h; simp_all
  · intro _; split
    · simp_all
    · rfl

end Bridge.Gen.InferN
