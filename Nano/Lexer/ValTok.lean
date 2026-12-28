/- Nano/Lexer/ValTok: a text whose comparisons all occur in the conditions of `if` (`ValSpec.noVal`, linear) is unchanged by the stage `ValSpec.vals` -/
import Nano.Lexer.DotSound
import Nano.Lexer.ValSpec

namespace ValSpec
open DsSpec

theorem split_hd {ts a r : List UInt64} (h : splitTok ts = some (a, r)) (h5 : a.headD 0 ≠ 5) (h14 : a.headD 0 ≠ 14) : a = [a.headD 0] := by
  match ts, h with
  | [], h => simp [splitTok] at h
  | k :: l, h =>
    simp only [splitTok] at h
    split at h
    · rename_i e; split at h <;> cases h; exact absurd rfl h5
    split at h
    · obtain ⟨⟨x, y⟩, -, e⟩ := Option.map_eq_some_iff.1 h; cases e; exact absurd rfl h14
    · cases h; rfl
theorem split_ne {ts : List UInt64} {a r : List UInt64} (h : splitTok ts = some (a, r)) : ts ≠ [] ∧ r.length < ts.length := by
  have := splitTok_len h; have e := splitTok_app h
  subst e; constructor
  · intro e; have := congrArg List.length e; simp only [List.length_append, List.length_nil] at this; omega
  · simp; omega

/-- an open parenthesis -/
def isP (s : Nat) : Bool := s == 7 || s == 8
theorem ban_pc : ∀ (l : List Nat), (ban l).countP isP = l.countP isP
  | [] => rfl
  | x :: l => by
    unfold ban; split
    · rename_i e; cases e; simp [isP]
    · rfl
theorem ban_app {U : List Nat} (hU : U ≠ []) (S : List Nat) : ban (U ++ S) = ban U ++ S := by
  match U, hU with
  | x :: U, _ =>
    by_cases e : x = 8
    · subst e; rfl
    · have : ∀ l, ban (x :: l) = x :: l := by intro l; unfold ban; split <;> simp_all
      rw [List.cons_append, this, this]; rfl
theorem ban_last : ∀ {U : List Nat} (hU : U ≠ []) (hU2 : ban U ≠ []), isP (U.getLast hU) = true → isP ((ban U).getLast hU2) = true := by
  intro U hU hU2 h
  match U, hU with
  | [x], _ =>
    by_cases e : x = 8
    · subst e; rfl
    · have : ban [x] = [x] := by unfold ban; split <;> simp_all
      simp only [this]; exact h
  | x :: y :: l, _ =>
    by_cases e : x = 8
    · subst e; simpa [ban] using h
    · have : ban (x :: y :: l) = x :: y :: l := by unfold ban; split <;> simp_all
      simp only [this]; exact h
theorem ban_ne {U : List Nat} (hU : U ≠ []) : ban U ≠ [] := by
  match U, hU with
  | x :: U, _ => unfold ban; split <;> simp_all

theorem lvl_small {k : UInt64} (h : lvl k ≠ 0) : k ≠ 5 ∧ k ≠ 14 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 32 ∧ k ≠ 33 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact h (by decide))

/-- a value that starts where no comparison may stand has none: `look` gives 0; the same from inside parentheses opened in it (`U`) -/
theorem look_noVal : ∀ (f : Nat) (ts : List UInt64) (S : List Nat) (st : Nat), noVal f ts S st = true →
    ((S.headD 0 ≠ 1 ∧ S.headD 0 ≠ 8) → ∀ g, ts.length < g → (look g ts 0 0 false false).1 = 0) ∧
    (∀ (U S0 : List Nat) (hU : U ≠ []) (g : Nat), S = U ++ S0 → isP (U.getLast hU) = true → (S0.headD 0 ≠ 1 ∧ S0.headD 0 ≠ 8) → ts.length < g →
      (look g ts (U.countP isP) 0 false false).1 = 0)
  | 0, _, _, _, h => by simp [noVal] at h
  | f + 1, ts, S, st, h => by
    unfold noVal at h
    cases hs : splitTok ts with
    | none =>
      rw [hs] at h; simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      constructor
      · intro _ g hg; cases g with
        | zero => simp at hg
        | succ g => simp [look, splitTok, kind]
      · intro U S0 hU g e hl
        match U, hU with
        | [x], _ => simp at e; have hl : isP x = true := hl; rw [← e.1] at hl; exact absurd hl (by decide)
        | x :: y :: l, _ => simp at e
    | some p =>
      obtain ⟨a, r⟩ := p
      rw [hs] at h
      dsimp only at h
      obtain ⟨-, hr⟩ := split_ne hs
      have hd := @split_hd ts a r hs
      generalize hk : a.headD 0 = k at h hd
      -- one step of `look` in parentheses
      have deep : ∀ (d g : Nat), ts.length < g + 1 → d ≠ 0 → look (g + 1) ts d 0 false false =
          (if a = [6] then look g r (d + 1) 0 false false else look g r (if a = [7] then d - 1 else d) 0 false false) := by
        intro d g _ hd0
        rw [look, hs]; dsimp only
        by_cases e : a = [6]
        · rw [ite_eq_left e, ite_eq_left e]
        · rw [ite_eq_right e, ite_eq_right e, ite_eq_left hd0]
      have pos : ∀ (U : List Nat) (hU : U ≠ []), isP (U.getLast hU) = true → U.countP isP ≠ 0 := by
        intro U hU hl; have := List.countP_pos_iff.2 ⟨_, List.getLast_mem hU, hl⟩; omega
      by_cases k6 : k = 6
      · subst k6; rw [ite_eq_left rfl] at h
        have ha : a = [6] := hd (by decide) (by decide)
        obtain ⟨-, I2⟩ := look_noVal f r _ _ h
        have p1 : isP (if st = 2 then 8 else 7) = true := by split <;> rfl
        constructor
        · intro hS g hg; cases g with
          | zero => omega
          | succ g =>
            rw [look, hs]; dsimp only; rw [ite_eq_left ha]
            have := I2 [if st = 2 then 8 else 7] S (by simp) g rfl (by simpa using p1) hS (by omega)
            simpa [p1] using this
        · intro U S0 hU g e hl h0 hg; cases g with
          | zero => omega
          | succ g =>
            rw [deep _ g hg (pos U hU hl), ite_eq_left ha]
            have := I2 ((if st = 2 then 8 else 7) :: U) S0 (by simp) g (by rw [e]; rfl) (by rw [List.getLast_cons hU]; exact hl) h0 (by omega)
            rw [List.countP_cons_of_pos p1] at this; exact this
      rw [ite_eq_right k6] at h
      have ha6 : a ≠ [6] := by rintro rfl; exact k6 hk.symm
      -- the same depth, any other token
      have flat : (S.headD 0 ≠ 1 ∧ S.headD 0 ≠ 8) → lvl k = 0 → (∀ g, r.length < g → a ≠ [7] → (look g r 0 0 false false).1 = 0) →
          ∀ g, ts.length < g → (look g ts 0 0 false false).1 = 0 := by
        intro _ h0 hq g hg; cases g with
        | zero => omega
        | succ g =>
          rw [look, hs]; dsimp only
          rw [ite_eq_right ha6, ite_eq_right (by simp)]
          split
          · rfl
          · rename_i hst
            rw [hk, ite_eq_right (by simp [h0])]
            split
            · exact hq g (by omega) (by rintro rfl; exact hst (by decide))
            · rfl
      by_cases k7 : k = 7
      · subst k7; rw [ite_eq_left rfl] at h
        simp only [Bool.and_eq_true] at h
        have ha : a = [7] := hd (by decide) (by decide)
        obtain ⟨I1, I2⟩ := look_noVal f r _ _ h.2
        constructor
        · intro hS; exact flat hS (by decide) (fun g _ hn => absurd ha hn)
        · intro U S0 hU g e hl h0 hg; cases g with
          | zero => omega
          | succ g =>
            rw [deep _ g hg (pos U hU hl), ite_eq_right ha6, ite_eq_left ha]
            match U, hU with
            | [x], _ =>
              have hl : isP x = true := hl
              subst e
              simpa [hl] using I1 h0 g (by omega)
            | x :: y :: l, _ =>
              subst e
              have hx : isP x = true := h.1
              have := I2 (y :: l) S0 (by simp) g rfl (by simpa using hl) h0 (by omega)
              rw [List.countP_cons_of_pos hx]; exact this
      rw [ite_eq_right k7] at h
      have ha7 : a ≠ [7] := by rintro rfl; exact k7 hk.symm
      have keep : ∀ st', noVal f r S st' = true → ∀ (U S0 : List Nat) (hU : U ≠ []) (g : Nat), S = U ++ S0 → isP (U.getLast hU) = true →
          (S0.headD 0 ≠ 1 ∧ S0.headD 0 ≠ 8) → ts.length < g → (look g ts (U.countP isP) 0 false false).1 = 0 := by
        intro st' h' U S0 hU g e hl h0 hg; cases g with
        | zero => omega
        | succ g =>
          rw [deep _ g hg (pos U hU hl), ite_eq_right ha6, ite_eq_right ha7]
          exact (look_noVal f r _ _ h').2 U S0 hU g e hl h0 (by omega)
      by_cases k32 : k = 32
      · subst k32; rw [ite_eq_left rfl] at h
        obtain ⟨-, I2⟩ := look_noVal f r _ _ h
        have ha : a = [32] := hd (by decide) (by decide)
        constructor
        · intro hS g hg; cases g with
          | zero => omega
          | succ g => rw [look, hs, ha]; simp [stops, WITH, isOpnd, show lvl 32 = 0 by decide]
        · intro U S0 hU g e hl h0 hg; cases g with
          | zero => omega
          | succ g =>
            rw [deep _ g hg (pos U hU hl), ite_eq_right ha6, ite_eq_right ha7]
            have := I2 (1 :: U) S0 (by simp) g (by rw [e]; rfl) (by rw [List.getLast_cons hU]; exact hl) h0 (by omega)
            rw [List.countP_cons_of_neg (by decide)] at this; exact this
      rw [ite_eq_right k32] at h
      by_cases k33 : k = 33
      · subst k33; rw [ite_eq_left rfl] at h
        simp only [Bool.and_eq_true] at h
        have ha : a = [33] := hd (by decide) (by decide)
        obtain ⟨-, I2⟩ := look_noVal f r _ _ h.2
        constructor
        · intro hS g hg; cases g with
          | zero => omega
          | succ g => rw [look, hs, ha]; simp [stops, WITH, kind]
        · intro U S0 hU g e hl h0 hg; cases g with
          | zero => omega
          | succ g =>
            rw [deep _ g hg (pos U hU hl), ite_eq_right ha6, ite_eq_right ha7]
            subst e
            match U, hU with
            | [x], _ =>
              have hl : isP x = true := hl
              have hx := h.1.1; simp at hx; subst hx; exact absurd hl (by decide)
            | x :: y :: l, _ =>
              have hx := h.1.1; simp at hx; subst hx
              have := I2 (ban (y :: l)) S0 (ban_ne (by simp)) g (by rw [List.cons_append, List.tail_cons, ban_app (by simp)]) (ban_last (by simp) _ (by simpa using hl)) h0 (by omega)
              rw [ban_pc] at this; rw [List.countP_cons_of_neg (by decide)]; exact this
      rw [ite_eq_right k33] at h
      by_cases l0 : lvl k = 0
      · rw [ite_eq_right (by simp [l0])] at h
        have rest : ∀ st', noVal f r S st' = true → _ := fun st' h' =>
          (⟨fun hS => flat hS l0 (fun g hg _ => (look_noVal f r _ _ h').1 hS g hg), keep st' h'⟩ :
            ((S.headD 0 ≠ 1 ∧ S.headD 0 ≠ 8) → ∀ g, ts.length < g → (look g ts 0 0 false false).1 = 0) ∧
            (∀ (U S0 : List Nat) (hU : U ≠ []) (g : Nat), S = U ++ S0 → isP (U.getLast hU) = true → (S0.headD 0 ≠ 1 ∧ S0.headD 0 ≠ 8) → ts.length < g →
              (look g ts (U.countP isP) 0 false false).1 = 0))
        split at h
        · simp only [Bool.and_eq_true] at h; exact rest _ h.2
        · simp only [Bool.and_eq_true] at h; exact rest _ h.2
      · rw [ite_eq_left l0] at h
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        exact ⟨fun hS => absurd h.1.2 (by omega), keep _ h.2⟩

/-- the stacks agree: a parenthesis after which no comparison may come (7) is one of a value (7) or of a condition (8) -/
inductive Rl : List Nat → List Nat → Prop
  | nil : Rl [] []
  | same {S cs : List Nat} (s : Nat) : s < 2 ∨ 6 < s → Rl S cs → Rl (s :: S) (s :: cs)
  | par {S cs : List Nat} : Rl S cs → Rl (7 :: S) (8 :: cs)
theorem Rl.tail {S cs : List Nat} (h : Rl S cs) : Rl S.tail cs.tail := by cases h <;> first | exact .nil | assumption
theorem Rl.ban {S cs : List Nat} (h : Rl S cs) : Rl (ban S) cs := by
  cases h with
  | nil => exact .nil
  | @same S cs s hs h =>
    by_cases e : s = 8
    · subst e; exact .par h
    · have : ValSpec.ban (s :: S) = s :: S := by unfold ValSpec.ban; split <;> simp_all
      rw [this]; exact .same s hs h
  | par h => exact .par h
theorem Rl.hd {S cs : List Nat} (h : Rl S cs) : (cs.headD 0 < 2 ∨ 6 < cs.headD 0) ∧ (S.headD 0 = 1 → cs.headD 0 = 1) ∧ ((S.headD 0 = 7 ∨ S.headD 0 = 8) → (cs.headD 0 = 7 ∨ cs.headD 0 = 8)) := by
  cases h <;> simp <;> omega
theorem Rl.zero {cs : List Nat} (h : Rl [0] cs) : cs = [0] := by
  cases h with | same _ _ h => cases h; rfl
theorem ban_hd {S : List Nat} : (ban S).headD 0 ≠ 8 := by unfold ban; split <;> simp_all; rename_i h; cases S <;> simp_all

theorem noVal_go : ∀ (f : Nat) (ts : List UInt64) (S : List Nat) (st : Nat), noVal f ts S st = true → (st = 1 → S.headD 0 ≠ 1 ∧ S.headD 0 ≠ 8) →
    ∀ cs, Rl S cs → ∀ g, ts.length < g → go g ts cs st = some ts
  | 0, _, _, _, h => by simp [noVal] at h
  | f + 1, ts, S, st, h => by
    intro h1 cs hR g hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have L := (look_noVal _ _ _ _ h).1
    obtain ⟨c1, c2, c3⟩ := hR.hd
    unfold go
    rw [ite_eq_right (by rintro ⟨e, h2⟩; exact h2 (L (h1 e) _ (by omega)))]
    dsimp only
    rw [ite_eq_right (by rintro ⟨e, -⟩; unfold isV at e; have e := of_decide_eq_true e; omega)]
    unfold noVal at h
    cases hs : splitTok ts with
    | none =>
      rw [hs] at h; simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_left rfl, ite_eq_left hR.zero]
    | some p =>
      obtain ⟨a, r⟩ := p
      rw [hs] at h
      dsimp only at h
      obtain ⟨hne, hr⟩ := split_ne hs
      have hd := @split_hd ts a r hs
      have happ := splitTok_app hs
      rw [ite_eq_right hne, Option.bind_some]
      dsimp only
      generalize hk : a.headD 0 = k at h hd
      by_cases k6 : k = 6
      · subst k6; rw [ite_eq_left rfl] at h ⊢
        have ha : a = [6] := hd (by decide) (by decide)
        have := noVal_go f r _ _ h (by intro e; split at e <;> simp_all) ((if st = 2 then 8 else 7) :: cs) (.same _ (by split <;> omega) hR) g (by omega)
        rw [this, happ, ha]; rfl
      rw [ite_eq_right k6] at h ⊢
      by_cases k7 : k = 7
      · subst k7; rw [ite_eq_left rfl] at h ⊢
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        have ha : a = [7] := hd (by decide) (by decide)
        rw [ite_eq_left (c3 h.1), noVal_go f r _ _ h.2 (by simp) _ hR.tail g (by omega), happ, ha]; rfl
      rw [ite_eq_right k7] at h ⊢
      by_cases k32 : k = 32
      · subst k32; rw [ite_eq_left rfl] at h ⊢
        have ha : a = [32] := hd (by decide) (by decide)
        rw [noVal_go f r _ _ h (by simp) _ (.same 1 (by omega) hR) g (by omega), happ, ha]; rfl
      rw [ite_eq_right k32] at h ⊢
      by_cases k33 : k = 33
      · subst k33; rw [ite_eq_left rfl] at h ⊢
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
        have ha : a = [33] := hd (by decide) (by decide)
        rw [ite_eq_left (c2 h.1.1), noVal_go f r _ _ h.2 (fun _ => ⟨h.1.2, ban_hd⟩) _ hR.tail.ban g (by omega), happ, ha]; rfl
      rw [ite_eq_right k33] at h ⊢
      rw [ite_eq_right (by rintro ⟨(e | e), -⟩ <;> omega)]
      by_cases l0 : lvl k = 0
      · rw [ite_eq_right (by simp [l0])] at h
        have l2 : ¬ 2 ≤ lvl k := by omega
        split at h
        · rename_i kk
          simp only [Bool.and_eq_true, bne_iff_ne] at h
          rw [ite_eq_left kk, noVal_go f r _ _ h.2 (fun _ => h.1) _ hR g (by omega),
            ite_eq_right (by rcases kk with e | e | e | e | e | e <;> subst e <;> decide), happ]; rfl
        · rename_i kk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          rw [ite_eq_right kk, ite_eq_right l2, noVal_go f r _ _ h.2 (by simp) _ hR g (by omega),
            ite_eq_right (by rintro ⟨x, y⟩; rw [UInt64.le_iff_toNat_le] at x y; have := h.1; rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt] at this; omega), happ]; rfl
      · rw [ite_eq_left l0] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have kk : ¬ (k = 9 ∨ k = 19 ∨ k = 34 ∨ k = 13 ∨ k = 15 ∨ k = 102) := by
          rintro (e | e | e | e | e | e) <;> subst e <;> exact l0 (by decide)
        rw [ite_eq_right kk, noVal_go f r _ _ h.2 (by split <;> simp) _ hR g (by omega),
          ite_eq_right (by rintro ⟨x, y⟩; rw [UInt64.le_iff_toNat_le] at x; have := h.1.1; rw [UInt64.lt_iff_toNat_lt] at this; omega), happ]; rfl

theorem vals_id {ts : List UInt64} (h : noVal (ts.length + 1) ts [0] 0 = true) (hl : ts.length < 2 ^ 24) : vals ts = some ts := by
  unfold vals
  rw [noVal_go _ _ _ _ h (by simp) [0] (.same 0 (by omega) .nil) _ (by omega), Option.bind_some]
  dsimp only
  have : ¬ (ts.length < ts.length ∧ ¬ (ts.getD 0 0 = 107 ∧ ts.getD 3 0 = 37)) := fun h => Nat.lt_irrefl _ h.1
  rw [ite_eq_right this]
  exact ite_eq_left hl

end ValSpec
