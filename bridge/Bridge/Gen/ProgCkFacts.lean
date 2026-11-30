/- Bridge.Gen.ProgCkFacts: ProgCk0's conjuncts that are facts about the program alone.
(1) table extension: `infer`, `Thm.ok` and `kbOkB` survive extending the table (`closeTab` extends `fragTab` when no
program head is `Decidable` / `instDecidableEqBool`), so `progOnlyB`'s `fragTab` conjuncts give ProgCk0's `closeTab`
ones. -/
import Bridge.Gen.ProgAll
import Bridge.Close.Gen

namespace Bridge.Gen.ProgCkFacts
open ConLeche Bridge Bridge.Real Bridge.Real.Engine Bridge.Gen
open Bridge.Real.NanoDen (nm)

/-- `tab'` extends `tab` -/
def Ext (tab tab' : Tab) : Prop := ∀ n h, tab n = some h → tab' n = some h

section
variable {tab tab' : Tab} {eqs : List (Expr × Expr)} {Γ : List Expr}

mutual
theorem infer_ext (hx : Ext tab tab') :
    ∀ (k : Nat) (e T : Expr), infer tab eqs Γ k e = some T → infer tab' eqs Γ k e = some T
  | 0, _, _, h => by simp [infer] at h
  | k + 1, e, T, h => by
    unfold infer at h ⊢
    split at h
    · exact h
    · exact h
    · exact h
    · split at h
      · rename_i n us as hsp
        split at h
        · rename_i hd htn
          split at h
          · rename_i hc
            rw [hx n hd htn]; dsimp only
            have hc' : us.length = hd.ps.length ∧ chkArgs tab' eqs Γ k hd.ps us hd.Ts as [] = true :=
              And.intro hc.1 (chkArgs_ext hx k _ _ _ _ _ hc.2)
            simp only [hc']; exact h
          · cases h
        · cases h
      · cases h
theorem chkArgs_ext (hx : Ext tab tab') :
    ∀ (k : Nat) (ps : List Name) (us : List Level) (Ts as done : List Expr),
    chkArgs tab eqs Γ k ps us Ts as done = true → chkArgs tab' eqs Γ k ps us Ts as done = true
  | 0, _, _, _, _, _, h => by simp [chkArgs] at h
  | _ + 1, _, _, [], [], _, _ => by simp [chkArgs]
  | k + 1, ps, us, T :: Ts, a :: as, done, h => by
    simp only [chkArgs, Bool.and_eq_true] at h ⊢
    refine ⟨?_, chkArgs_ext hx k ps us Ts as (a :: done) h.2⟩
    have h1 := h.1
    split at h1
    · rename_i Ta hTa
      rw [infer_ext hx k a Ta hTa]; exact h1
    · cases h1
  | _ + 1, _, _, [], _ :: _, _, h | _ + 1, _, _, _ :: _, [], _, h => by simp [chkArgs] at h
end

theorem tyOk_ext (hx : Ext tab tab') {k : Nat} {e S : Expr} (h : tyOk tab eqs Γ k e S = true) :
    tyOk tab' eqs Γ k e S = true := by
  unfold tyOk at h ⊢
  split at h
  · rename_i T hT; rw [infer_ext hx k _ _ hT]; exact h
  · cases h
end

theorem thmOk_ext {tab tab' : Tab} {eqs : List (Expr × Expr)} (hx : Ext tab tab') {t : Thm} {k : Nat}
    (h : t.ok tab eqs k = true) : t.ok tab' eqs k = true := by
  simp only [Thm.ok, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  exact ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, tyOk_ext hx e⟩, tyOk_ext hx f⟩, tyOk_ext hx g⟩

theorem kbOkB_ext {tab tab' : Tab} (hx : Ext tab tab') {thms : List Thm} (h : kbOkB tab thms = true) :
    kbOkB tab' thms = true := by
  unfold kbOkB at h ⊢
  refine List.all_eq_true.2 fun t ht => ?_
  have h1 := List.all_eq_true.1 h t ht
  split
  · rename_i n heq
    rw [heq] at h1
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h1 ⊢
    rcases h1 with h1 | h1
    · exact .inl h1
    · exact .inr (hx _ _ h1)
  · rfl

/-- the names `closeTab` adds before the program heads -/
def deqNames : List Name := Close.deqHeads.map (·.1)

theorem lookup_append_none {l₁ l₂ : List (Name × Head)} {n : Name} (h : l₁.lookup n = none) :
    (l₁ ++ l₂).lookup n = l₂.lookup n := by
  induction l₁ with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at h ⊢
    split at h
    · cases h
    · rename_i hne; simp only [List.cons_append, List.lookup, hne]; exact ih h

theorem lookup_append_some {l₁ l₂ : List (Name × Head)} {n : Name} {h : Head} (hs : l₁.lookup n = some h) :
    (l₁ ++ l₂).lookup n = some h := by
  induction l₁ with
  | nil => cases hs
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at hs ⊢
    split at hs
    · rename_i he; simp only [List.cons_append, List.lookup, he]; exact hs
    · rename_i hne; simp only [List.cons_append, List.lookup, hne]; exact ih hs

theorem lookup_none_of {l : List (Name × Head)} {n : Name} (h : n ∉ l.map (·.1)) : l.lookup n = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hb : (n == a) = false := by simpa using h.1
    simp only [List.lookup, hb]; exact ih h.2

/-- **`closeTab` extends `fragTab`** when no head of `ph` is a `deqHeads` name -/
theorem closeTab_ext {ph : List (Name × Head)} (hph : ∀ p ∈ ph, p.1 ∉ deqNames) :
    Ext (fragTab ph) (Close.closeTab ph) := by
  intro n h hs
  unfold fragTab fragTabL at hs
  unfold Close.closeTab Close.closeTabL
  rw [List.append_assoc]
  cases hp : fragPre.lookup n with
  | some h' =>
    rw [lookup_append_some hp] at hs
    rw [lookup_append_some hp, hs]
  | none =>
    rw [lookup_append_none hp] at hs
    rw [lookup_append_none hp]
    have hn : n ∉ deqNames := by
      obtain ⟨p, hp', hpn⟩ : ∃ p ∈ ph, p.1 = n := by
        clear hp
        induction ph with
        | nil => cases hs
        | cons q l ih =>
          obtain ⟨a, b⟩ := q
          simp only [List.lookup] at hs
          split at hs
          · rename_i he; exact ⟨(a, b), List.mem_cons_self .., (beq_iff_eq.1 he).symm⟩
          · obtain ⟨p, hp, e⟩ := ih (fun p hp => hph p (List.mem_cons_of_mem _ hp)) hs
            exact ⟨p, List.mem_cons_of_mem _ hp, e⟩
      subst hpn; exact hph p hp'
    rw [lookup_append_none (lookup_none_of hn)]; exact hs

/-- **ProgCk0's `kbOkB` and `fragThms` conjuncts from `progOnlyB`**, for any program whose heads avoid `deqNames` -/
theorem close_of_progOnly {K kf : Nat} {o : List (String × ExprSpec.X × ExprSpec.X)}
    (hph : ∀ p ∈ progHeadsF kf o, p.1 ∉ deqNames) (h : progOnlyB K kf o = true) :
    progOkB kf o = true ∧ GenMain.sigFlatB o = true ∧
      kbOkB (Close.closeTab (progHeadsF kf o)) (fragThms kf o) = true ∧
      (fragThms kf o).all (fun t => t.ok (Close.closeTab (progHeadsF kf o)) fragEqs K) = true := by
  obtain ⟨h1, h2, h3, h4⟩ := progOnlyB_parts h
  have hx := closeTab_ext hph
  exact ⟨h1, h2, kbOkB_ext hx h3, List.all_eq_true.2 fun t ht => thmOk_ext hx (List.all_eq_true.1 h4 t ht)⟩

end Bridge.Gen.ProgCkFacts
