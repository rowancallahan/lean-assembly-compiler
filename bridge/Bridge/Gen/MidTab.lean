/- Bridge.Gen.MidTab: the program-only facts survive inserting a list `D` between the prelude and the program
heads (CLOSE-B's `closeTab = (fragPre ++ deqHeads ++ ph).lookup`), when no program head name is a `D` name. -/
import Bridge.Gen.KProg
import Bridge.Gen.AuxTab
import Bridge.Gen.PreThmsOk

namespace Bridge.Gen
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec Bridge.GenNorm

def midTab (D ph : List (Name × Head)) : Tab := fun n => (fragPre ++ D ++ ph).lookup n

theorem midTab_ext {D ph : List (Name × Head)} (hD : ∀ p ∈ ph, D.lookup p.1 = none) :
    ∀ n hd, fragTab ph n = some hd → midTab D ph n = some hd := by
  intro n hd h
  unfold fragTab fragTabL at h; unfold midTab
  rw [List.append_assoc]
  cases hp : fragPre.lookup n with
  | some q =>
    rw [lookup_append_some _ hp]; rw [lookup_append_some _ hp] at h; exact h
  | none =>
    rw [Gen.lookup_append_none _ hp] at h ⊢
    have hn : D.lookup n = none := by
      obtain ⟨p, hpm, rfl⟩ : ∃ p ∈ ph, p.1 = n := by
        induction ph with
        | nil => simp at h
        | cons q ph ih =>
          by_cases e : q.1 = n
          · exact ⟨q, by simp, e⟩
          · have : (q :: ph).lookup n = ph.lookup n := by
              obtain ⟨a, b⟩ := q; simp only at e; simp [List.lookup, beq_false_of_ne (Ne.symm e)]
            rw [this] at h
            obtain ⟨p, hp, e'⟩ := ih (fun p hp => hD p (by simp [hp])) h
            exact ⟨p, by simp [hp], e'⟩
      exact hD p hpm
    rw [Gen.lookup_append_none _ hn]; exact h

theorem kbOk_mono {tab tab' : Tab} (hm : ∀ n hd, tab n = some hd → tab' n = some hd) {thms : List Thm}
    (h : kbOkB tab thms = true) : kbOkB tab' thms = true := by
  unfold kbOkB at h ⊢
  simp only [List.all_eq_true] at h ⊢
  intro t ht
  have h1 := h t ht
  revert h1
  split
  · simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
    rintro (h1 | h1)
    · exact Or.inl h1
    · exact Or.inr (hm _ _ h1)
  · intro; rfl

/-- the program heads' names: a def's `trName`, or an aux name -/
theorem progHeads_keys {kf : Nat} {o : List (String × X × X)} :
    ∀ p ∈ progHeadsF kf o, (∃ e ∈ o, p.1 = trName e.1) ∨ isAuxName p.1 = true := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨e, he, hq⟩ := List.mem_filterMap.1 hp
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact Or.inl ⟨e, he, rfl⟩
  · obtain ⟨t, -, ht⟩ := List.mem_filterMap.1 hp
    have := auxHead_name ht
    exact Or.inr (isAux_of this)

/-- **C9–C12 core**: `progOnlyB`'s `kbOkB` and `Thm.ok` conjuncts at the table with `D` inserted -/
theorem progOnly_mid {K kf : Nat} {o : List (String × X × X)} {D : List (Name × Head)}
    (h : progOnlyB K kf o = true)
    (hDdef : ∀ e ∈ o, D.lookup (trName e.1) = none) (hDaux : ∀ p ∈ D, isAuxName p.1 = false) :
    kbOkB (midTab D (progHeadsF kf o)) (fragThms kf o) = true ∧
    (fragThms kf o).all (fun t => t.ok (midTab D (progHeadsF kf o)) fragEqs K) = true := by
  obtain ⟨-, -, hkb, hok⟩ := progOnlyB_parts h
  have hD : ∀ p ∈ progHeadsF kf o, D.lookup p.1 = none := fun p hp => by
    rcases progHeads_keys p hp with ⟨e, he, e1⟩ | ha
    · rw [e1]; exact hDdef e he
    · exact lookup_none_of fun q hq e => by rw [← e, hDaux q hq] at ha; cases ha
  have hm := midTab_ext hD
  exact ⟨kbOk_mono hm hkb, List.all_eq_true.2 fun t ht => InferN.thmOk_tab_mono hm (List.all_eq_true.1 hok t ht)⟩

end Bridge.Gen
