/- Nano/Lexer/NlSound: **the lexer `C.s10` is sound for `LexSpec.LexesN`** (Nano/Lexer/NlSpec.lean): `l27` is
`LexSpec.bal`, and `s10` is the raw lexer `s43` (`s43_sound`) when the tokens are balanced, else the lexer loop `s9`
with the offsets of the layout scan (`s9_sound`, `l28_eq`). -/
import Nano.Lexer.LaySound
import Nano.Lexer.NlSpec
import Nano.Main.Sem
namespace LexSpec
open C LaySpec

/-- `l27` is `cnt` -/
theorem l27_eq (t : Buf) (ht : t.length < 2 ^ 62) : ∀ (n : Nat) (i m a b : UInt64), i.toNat ≤ t.length + 9 →
    (m = 0 ∨ m = 1) → a.toNat ≤ i.toNat → b.toNat ≤ i.toNat →
    l27 n t i m a b = bv (cnt n (t.drop i.toNat) (m == 1) a.toNat b.toNat)
  | 0, i, m, a, b, _, _, _, _ => by simp [l27, cnt, bv]
  | n + 1, i, m, a, b, hi, hm, ha, hb => by
      unfold l27
      have bs : (i < bsize t) ↔ i.toNat < t.length := by rw [ult]; simp only [bsize]; rw [u64_of _ (by omega)]
      have R : ∀ (i' m' a' b' : UInt64) (j : Nat) (mb : Bool) (an bn : Nat), i'.toNat = j → j ≤ t.length + 9 →
          (m' = 0 ∨ m' = 1) → (m' == 1) = mb → a'.toNat = an → b'.toNat = bn → an ≤ j → bn ≤ j →
          l27 n t i' m' a' b' = bv (cnt n (t.drop j) mb an bn) := by
        intro i' m' a' b' j mb an bn h1 h2 h3 h4 h5 h6 h7 h8
        subst h1 h4 h5 h6; exact l27_eq t ht n i' m' a' b' h2 h3 h7 h8
      by_cases c : i.toNat < t.length
      · rw [ite_eq_left (bs.2 c)]
        have hd : t.drop i.toNat = bget t i :: t.drop (i.toNat + 1) := by
          rw [List.drop_eq_getElem_cons c]; simp [bget, List.getD, c]
        have i1 : (i + 1).toNat = i.toNat + 1 := inc1 (by omega)
        have i2 : (i + 2).toNat = i.toNat + 2 := inc2 (by omega)
        have i9 : (i + 9).toNat = i.toNat + 9 := inc 9 (by omega) (by omega)
        have a1 : (a + 1).toNat = a.toNat + 1 := inc1 (by omega)
        have b1 : (b + 1).toNat = b.toNat + 1 := inc1 (by omega)
        have t2 : (t.drop (i.toNat + 1)).tail = t.drop (i.toNat + 2) := by simp [List.tail_drop]
        have t9 : (t.drop (i.toNat + 1)).drop 8 = t.drop (i.toNat + 9) := by simp [List.drop_drop]
        rw [hd]
        generalize bget t i = k
        dsimp only
        rcases hm with rfl | rfl
        · simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false, cnt, beq_iff_eq, t9]
          by_cases k5 : k = 5
          · rw [ite_eq_left k5, ite_eq_left k5]
            exact R (i + 9) 0 a b _ false _ _ i9 (by omega) (Or.inl rfl) rfl rfl rfl (by omega) (by omega)
          rw [ite_eq_right k5, ite_eq_right k5]
          by_cases k14 : k = 14
          · rw [ite_eq_left k14, ite_eq_left (.inl k14)]
            exact R (i + 1) 1 a b _ true _ _ i1 (by omega) (Or.inr rfl) rfl rfl rfl (by omega) (by omega)
          rw [ite_eq_right k14]
          by_cases k88 : k = 88
          · rw [ite_eq_left k88, ite_eq_left (.inr k88)]
            exact R (i + 1) 1 a b _ true _ _ i1 (by omega) (Or.inr rfl) rfl rfl rfl (by omega) (by omega)
          rw [ite_eq_right k88, ite_eq_right (show ¬ (k = 14 ∨ k = 88) from fun z => z.elim k14 k88)]
          by_cases k2 : k = 2
          · rw [ite_eq_left k2, ite_eq_left k2]
            exact R (i + 1) 0 (a + 1) b _ false _ _ i1 (by omega) (Or.inl rfl) rfl a1 rfl (by omega) (by omega)
          rw [ite_eq_right k2, ite_eq_right k2]
          by_cases k13 : k = 13
          · rw [ite_eq_left k13, ite_eq_left k13]
            exact R (i + 1) 0 a (b + 1) _ false _ _ i1 (by omega) (Or.inl rfl) rfl rfl b1 (by omega) (by omega)
          rw [ite_eq_right k13, ite_eq_right k13]
          exact R (i + 1) 0 a b _ false _ _ i1 (by omega) (Or.inl rfl) rfl rfl rfl (by omega) (by omega)
        · simp only [beq_self_eq_true, ite_true, cnt, beq_iff_eq, t2]
          by_cases k0 : k = 0
          · rw [ite_eq_left k0, ite_eq_left k0]
            exact R (i + 1) 0 a b _ false _ _ i1 (by omega) (Or.inl rfl) rfl rfl rfl (by omega) (by omega)
          · rw [ite_eq_right k0, ite_eq_right k0]
            exact R (i + 2) 1 a b _ true _ _ i2 (by omega) (Or.inr rfl) rfl rfl rfl (by omega) (by omega)
      · rw [ite_eq_right (fun h => c (bs.1 h))]
        have : t.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
        rw [this]; simp only [cnt]; rw [ub]; rfl

theorem l27_bal (t : Buf) (ht : t.length < 2 ^ 62) : l27 16777216 t 0 0 0 0 = bv (bal t) := by
  rw [l27_eq t ht 16777216 0 0 0 0 (by simp) (Or.inl rfl) (by simp) (by simp)]; rfl

/-- the computed `lexS` is sound for `LexesS` -/
theorem lexS_sound (n : Nat) : ∀ (f : Nat) (s : List Nat) (l : List UInt8) (t : List UInt64),
    lexS n f s l = some t → LexesS n s l t
  | 0, _, _, _, h => by simp [lexS] at h
  | f + 1, s, l, t, h => by
      unfold lexS at h
      split at h
      · rename_i hs
        obtain ⟨t', h', rfl⟩ := Option.map_eq_some_iff.1 h
        cases s with
        | nil => simp at hs
        | cons i s' =>
          simp only [List.head?_cons, Option.any_some, beq_iff_eq] at hs
          exact .site hs (lexS_sound n f s' l t' h')
      · rename_i hs
        have NS : ∀ i, s.head? = some i → i + l.length ≠ n := fun i hi e => hs (by simp [hi, e])
        cases l with
        | nil =>
          simp only at h
          cases s with
          | nil => simp at h; subst h; exact .nil
          | cons _ _ => simp at h
        | cons c r =>
          simp only at h
          obtain ⟨⟨e, r'⟩, hst, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨t', h', rfl⟩ := Option.map_eq_some_iff.1 h
          exact .cons NS hst (lexS_sound n f s r' t' h')

/-- at most 9 words per byte and one per offset -/
theorem lexesS_len {n : Nat} {s : List Nat} {l : List UInt8} {t : List UInt64} (h : LexesS n s l t) :
    t.length ≤ 9 * l.length + s.length := by
  induction h with
  | nil => simp
  | site _ _ ih => simp only [List.length_cons]; omega
  | cons _ hs _ ih => have := NanoMain.step_len _ _ _ hs; simp only [List.length_append]; omega

theorem LexesN.len {x : List UInt8} {t : List UInt64} (h : LexesN x t) : t.length ≤ 10 * x.length := by
  obtain ⟨t0, h0, h1⟩ := h
  split at h1
  · subst h1; have := NanoMain.lexes_len h0; omega
  · have := lexesS_len h1; have := sites_len x; omega

/-- the two cases of `s10` on a text shorter than 2^31 bytes with a nonempty result -/
theorem s10_cases (x : List UInt8) (hx : x.length < 2 ^ 31) (ht : s10 x ≠ []) :
    (Lexes x (s10 x) ∧ bal (s10 x) = true) ∨
      (Lexes x (s43 x) ∧ bal (s43 x) = false ∧ LexesS x.length (sites x) x (s10 x)) := by
  have E : s10 x = if l27 16777216 (s43 x) 0 0 0 0 == 1 then s43 x else s9 16777216 x 0 bnew (l28 x) 0 := rfl
  by_cases h0 : s43 x = []
  · rw [E, h0] at ht
    exact absurd rfl ht
  have L0 := s43_sound x (by omega) _ rfl h0
  have len0 := NanoMain.lexes_len L0
  have B := l27_bal (s43 x) (by omega)
  rw [B, bvb1] at E
  cases hb : bal (s43 x) with
  | true =>
    rw [hb] at E; simp only [ite_true] at E
    exact Or.inl ⟨E ▸ L0, E ▸ hb⟩
  | false =>
    rw [hb] at E; simp only [Bool.false_eq_true, ite_false] at E
    rw [E] at ht
    obtain ⟨t', hL, e⟩ := s9_sound 16777216 x 0 bnew _ (l28 x) 0 (sites x) (bv (scanOk x))
      ⟨l28_eq x (by omega), fun j hj => by have := sites_lt x j hj; omega, by have := sites_len x; omega, by simp⟩
      (by omega) (by simp) rfl ht
    have e' : s9 16777216 x 0 bnew (l28 x) 0 = t' := e
    refine Or.inr ⟨L0, rfl, ?_⟩
    rw [E, e']; simpa using hL

/-- **Lexer soundness**: if `C.s10` returns a nonempty buffer, the text lexes to exactly that buffer (`LexesN`,
Nano/Lexer/NlSpec.lean; texts under 2^31 bytes) -/
theorem s10_sound (x : List UInt8) (hx : x.length < 2 ^ 31) (t : Buf) (h : s10 x = t) (ht : t ≠ []) : LexesN x t := by
  subst h
  rcases s10_cases x hx ht with ⟨hL, hb⟩ | ⟨hL, hb, hN⟩
  · exact ⟨_, hL, by rw [hb]; rfl⟩
  · exact ⟨_, hL, by rw [hb]; exact hN⟩

/-- the lexer's output is shorter than 2^24 words on a text of at most 2^20 bytes -/
theorem s10_len (x : List UInt8) (hx : x.length ≤ 2 ^ 20) : (s10 x).length < 2 ^ 24 := by
  by_cases ht : s10 x = []
  · rw [ht]; decide
  have := (s10_sound x (by omega) _ rfl ht).len
  omega

end LexSpec
