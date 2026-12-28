/- Nano/Lexer/TypName: names in the types stage: `t200` to `t206` (Typ.lean) against `pieces`, `path` (TypSpec.lean).
A name is given by the position of its words behind the `14`: `identTok (t.drop i) = some (m, _)`. -/
import Nano.Lexer.DsSound
import Nano.Lexer.Typ
import Nano.Lexer.TypSpec
namespace TypSound
open C DsSpec TypSpec

theorem getU {t : Buf} {i : UInt64} (k : UInt64) (h : i.toNat + k.toNat < 18446744073709551616) :
    bget t (i + k) = t.getD (i.toNat + k.toNat) 0 := by
  rw [BufL.bget_eq_getD, UInt64.toNat_add, Nat.mod_eq_of_lt (by simpa using h)]
theorem toU {i k : UInt64} (h : i.toNat + k.toNat < 18446744073709551616) : (i + k).toNat = i.toNat + k.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simpa using h)]

/-- the two forms of a name: its end, or a character and the rest -/
theorem ident_cases {l m r : W} (h : identTok l = some (m, r)) :
    (m = [0] ∧ l = 0 :: r) ∨ ∃ b l' m', l = 1 :: b :: l' ∧ m = 1 :: b :: m' ∧ identTok l' = some (m', r) := by
  unfold identTok at h
  split at h
  · simp at h; exact .inl ⟨h.1.symm, by rw [h.2]⟩
  · rename_i b l'
    simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨m', r', h, rfl, rfl⟩ := h
    exact .inr ⟨b, l', m', rfl, rfl, h⟩
  · simp at h
/-- the same for a name in the buffer -/
theorem name_cases {t : Buf} {i : UInt64} {m r : W} (ht : t.length < 16777216) (h : identTok (t.drop i.toNat) = some (m, r)) :
    i.toNat < t.length ∧ ((bget t i = 0 ∧ m = [0]) ∨
    ∃ b m', bget t i = 1 ∧ bget t (i + 1) = b ∧ m = 1 :: b :: m' ∧ (i + 2).toNat = i.toNat + 2 ∧ i.toNat + 2 < t.length ∧ identTok (t.drop (i + 2).toNat) = some (m', r)) := by
  have hi : i.toNat < t.length := by
    rcases Nat.lt_or_ge i.toNat t.length with h' | h'
    · exact h'
    · rw [List.drop_eq_nil_of_le h'] at h; simp [identTok] at h
  refine ⟨hi, ?_⟩
  rcases ident_cases h with ⟨h1, h2⟩ | ⟨b, l', m', h1, h2, h3⟩
  · rw [drop_cons' hi] at h2; exact .inl ⟨by rw [BufL.bget_eq_getD]; exact (List.cons.inj h2).1, h1⟩
  · have e := h1; rw [drop_cons' hi] at h1; injection h1 with a1 a2
    have hi1 : i.toNat + 1 < t.length := by
      rcases Nat.lt_or_ge (i.toNat + 1) t.length with h' | h'
      · exact h'
      · rw [List.drop_eq_nil_of_le h'] at a2; simp at a2
    rw [drop_cons' hi1] at a2; injection a2 with a2 a3
    have a4 : (i + 2).toNat = i.toNat + 2 := add2 (by omega)
    have h3' : identTok (t.drop (i.toNat + 2)) = some (m', r) := by rw [show i.toNat + 2 = i.toNat + 1 + 1 from rfl, a3]; exact h3
    have hi2 : i.toNat + 2 < t.length := by
      rcases Nat.lt_or_ge (i.toNat + 2) t.length with h' | h'
      · exact h'
      · rw [List.drop_eq_nil_of_le h'] at h3'; simp [identTok] at h3'
    exact .inr ⟨b, m', by rw [BufL.bget_eq_getD]; exact a1, by rw [getU 1 (by simp; omega)]; exact a2, h2, a4, hi2, by rw [a4]; exact h3'⟩

theorem pieces_end : pieces [0] = [[14, 0]] := rfl
theorem pieces_dot (m : W) : pieces (1 :: 46 :: m) = [14, 0] :: pieces m := by simp [pieces]
theorem pieces_ne : ∀ m : W, pieces m ≠ []
  | [] => by simp [pieces]
  | [a] => by simp [pieces]
  | a :: b :: r => by
    unfold pieces; split
    · rename_i b' r' h; injection h with _ h; injection h with _ h; subst h
      split
      · simp
      · have := pieces_ne r
        split <;> simp_all
    · simp
theorem pieces_ch {b : UInt64} (hb : b ≠ 46) (m : W) : ∃ p ps, pieces m = p :: ps ∧ pieces (1 :: b :: m) = (14 :: 1 :: b :: p.drop 1) :: ps := by
  rcases h : pieces m with _ | ⟨p, ps⟩
  · exact absurd h (pieces_ne m)
  · exact ⟨p, ps, rfl, by simp [pieces, hb, h]⟩
theorem pieces_sum : ∀ m : W, ((pieces m).map (·.length)).sum ≤ m.length + 2 ∧ ∀ p ∈ pieces m, 1 ≤ p.length
  | [] => by simp [pieces]
  | [a] => by simp [pieces]
  | a :: b :: r => by
    have ih := pieces_sum r
    by_cases ha : a = 1
    · subst ha
      by_cases hb : b = 46
      · subst hb; rw [pieces_dot]; simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil]
        exact ⟨by omega, fun p hp => by rcases List.mem_cons.1 hp with rfl | hp; simp; exact ih.2 p hp⟩
      · obtain ⟨p, ps, e1, e2⟩ := pieces_ch hb r
        rw [e1] at ih; rw [e2]; simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_drop] at ih ⊢
        have := ih.2 p (by simp)
        exact ⟨by omega, fun q hq => by rcases List.mem_cons.1 hq with rfl | hq; simp; exact ih.2 q (by simp [hq])⟩
    · have : pieces (a :: b :: r) = [[14, 0]] := by unfold pieces; split <;> simp_all
      rw [this]; simp
theorem pieces_flat : ∀ m : W, ∃ m0 ps, pieces (m.flatMap (fun c => [1, c]) ++ [0]) = (14 :: m0.flatMap (fun c => [1, c]) ++ [0]) :: ps ∧ (∀ c ∈ m0, c ∈ m) ∧ (ps = [] → m0 = m)
  | [] => ⟨[], [], rfl, by simp, fun _ => rfl⟩
  | c :: m => by
    obtain ⟨m0, ps, h1, h2, h3⟩ := pieces_flat m
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    by_cases hc : c = 46
    · subst hc; rw [pieces_dot, h1]; exact ⟨[], _, rfl, by simp, by simp⟩
    · obtain ⟨p, ps', e1, e2⟩ := pieces_ch hc (m.flatMap (fun c => [1, c]) ++ [0])
      rw [h1] at e1; injection e1 with e1 e3; subst e1 e3
      exact ⟨c :: m0, ps, by rw [e2]; simp, fun d hd => by rcases List.mem_cons.1 hd with rfl | hd; simp; simp [h2 d hd], fun h => by rw [h3 h]⟩
/-- a piece starts with 14 -/
theorem pieces_head : ∀ {m p : W} {ps}, pieces m = p :: ps → p = 14 :: p.drop 1 := by
  intro m p ps h
  unfold pieces at h; split at h
  · split at h
    · injection h with h; subst h; rfl
    · split at h
      · injection h with h; subst h; rfl
      · simp at h
  · injection h with h; subst h; rfl
/-- a name without a dot is its only piece -/
theorem pieces_one : ∀ {l m r : W}, identTok l = some (m, r) → (pieces m).length = 1 → pieces m = [14 :: m] := by
  intro l
  induction l using identTok.induct with
  | case1 => intro m r h _; simp [identTok] at h; rw [← h.1]; rfl
  | case2 b l ih =>
    intro m r h h1
    rcases ident_cases h with ⟨_, h⟩ | ⟨b', l', m', h2, rfl, h3⟩
    · simp at h
    · injection h2 with _ h2; injection h2 with h2 h4; subst h2 h4
      by_cases hb : b = 46
      · subst hb; rw [pieces_dot] at h1; have := pieces_ne m'; cases e : pieces m' <;> simp_all
      · obtain ⟨p, ps, e1, e2⟩ := pieces_ch hb m'
        rw [e2] at h1 ⊢; simp at h1; subst h1
        have := ih h3 (by rw [e1]; rfl); rw [this] at e1; injection e1 with e1; subst e1; rfl
  | case3 l h1 h2 => intro m r h; unfold identTok at h; split at h <;> simp_all

/-- what follows a piece at `j`: the pieces `ps` -/
def PathAt (t : Buf) (j : UInt64) (ps : List W) : Prop :=
  0 < j.toNat ∧ j.toNat < t.length ∧ ((bget t j = 0 ∧ ps = []) ∨
    ∃ m r, bget t j = 1 ∧ bget t (j + 1) = 46 ∧ identTok (t.drop (j + 2).toNat) = some (m, r) ∧ ps = pieces m)

/-- `t200`: the first piece of the name at `i` is the (dotless) name at `b` -/
theorem t200_ok {t : Buf} (ht : t.length < 16777216) : ∀ (n : Nat) (i b : UInt64) (m r mb rb : W), t.length - b.toNat < n →
    0 < i.toNat → identTok (t.drop i.toNat) = some (m, r) → identTok (t.drop b.toNat) = some (mb, rb) → pieces mb = [14 :: mb] →
    if t200 n t i b = 0 then ∀ ps, pieces m ≠ (14 :: mb) :: ps else ∃ ps, pieces m = (14 :: mb) :: ps ∧ PathAt t (t200 n t i b) ps
  | 0, _, _, _, _, _, _, hn, _, _, _, _ => by omega
  | n + 1, i, b, m, r, mb, rb, hn, hi, H, Hb, hp => by
    obtain ⟨li, C⟩ := name_cases ht H
    obtain ⟨lb, Cb⟩ := name_cases ht Hb
    have ne : i ≠ 0 := by intro e; rw [e] at hi; simp at hi
    simp only [t200]
    rcases Cb with ⟨b0, rfl⟩ | ⟨cb, mb', b1, b2, rfl, b3, b4, b5⟩
    · rcases C with ⟨i0, rfl⟩ | ⟨c, m', i1, i2, rfl, i3, i4, i5⟩
      · simp only [b0, i0, beq_self_eq_true, ite_true, ne, ite_false]
        exact ⟨[], rfl, hi, li, .inl ⟨i0, rfl⟩⟩
      · by_cases hc : c = 46
        · subst hc; simp only [b0, i1, i2, beq_self_eq_true, ite_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false, ne]
          exact ⟨_, pieces_dot m', hi, li, .inr ⟨m', r, i1, i2, i5, rfl⟩⟩
        · simp only [b0, i1, i2, beq_self_eq_true, ite_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false, beq_iff_eq, hc]
          intro ps; obtain ⟨p, ps', e1, e2⟩ := pieces_ch hc m'; rw [e2]; simp
    · have hcb : cb ≠ 46 := by
        intro e; subst e; rw [pieces_dot] at hp; have := pieces_ne mb'; simp_all
      obtain ⟨pb, pbs, e1, e2⟩ := pieces_ch hcb mb'
      rw [e2] at hp
      have e3 : pbs = [] := by injection hp
      subst e3
      have hp' : pieces mb' = [14 :: mb'] := pieces_one b5 (by rw [e1]; rfl)
      rcases C with ⟨i0, rfl⟩ | ⟨c, m', i1, i2, rfl, i3, i4, i5⟩
      · simp only [b1, i0, beq_self_eq_true, ite_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false]
        intro ps; rw [pieces_end]; simp
      · by_cases hc : c = cb
        · subst hc
          simp only [b1, b2, i1, i2, beq_self_eq_true, ite_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false]
          have IH := t200_ok ht n (i + 2) (b + 2) m' r mb' rb (by omega) (by omega) i5 b5 hp'
          obtain ⟨p, ps', e4, e5⟩ := pieces_ch hcb m'
          rw [e5]
          split at IH
          · rw [ite_eq_left (by assumption)]
            intro ps h; injection h with h _; injection h with _ h; injection h with _ h; injection h with _ h
            exact IH ps' (by rw [e4, pieces_head e4, h])
          · rw [ite_eq_right (by assumption)]
            obtain ⟨ps, h1, h2⟩ := IH
            rw [e4] at h1; injection h1 with h1 h3; subst h1 h3
            exact ⟨ps', rfl, h2⟩
        · simp only [b1, b2, i1, i2, ite_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false, beq_iff_eq, hc]
          intro ps
          by_cases h46 : c = 46
          · subst h46; rw [pieces_dot]; simp
          · obtain ⟨p, ps', e4, e5⟩ := pieces_ch h46 m'; rw [e5]; intro h; injection h with h _; injection h with _ h; injection h with _ h; injection h with h _; exact hc h

/-- `t201`: no dot -/
theorem t201_ok {t : Buf} (ht : t.length < 16777216) : ∀ (n : Nat) (i : UInt64) (m r : W), t.length - i.toNat < n →
    identTok (t.drop i.toNat) = some (m, r) → t201 n t i = if (pieces m).length = 1 then 1 else 0
  | 0, _, _, _, hn, _ => by omega
  | n + 1, i, m, r, hn, H => by
    obtain ⟨li, C⟩ := name_cases ht H
    simp only [t201]
    rcases C with ⟨i0, rfl⟩ | ⟨c, m', i1, i2, rfl, i3, i4, i5⟩
    · simp [i0, pieces_end]
    · by_cases hc : c = 46
      · subst hc; have := pieces_ne m'; rw [pieces_dot]; simp [i1, i2, this]
      · obtain ⟨p, ps, e1, e2⟩ := pieces_ch hc m'
        have IH := t201_ok ht n (i + 2) m' r (by omega) i5
        rw [e2]; simp [i1, i2, hc, IH, e1]
end TypSound
