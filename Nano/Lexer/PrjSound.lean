/- Nano/Lexer/PrjSound: the code of the projection stage (`C.t164` to `C.t169`, `C.t270` to `C.t273`) meets `PrjSpec.prj`. -/
import Nano.Lexer.DotSound
import Nano.Lexer.TypRead
import Nano.Lexer.ChrSound
import Nano.Lexer.PrjSpec
namespace PrjSpec
open C DsSpec TypSpec TypSound DotSpec
variable {t : Buf}

/-- the token at `i` is the word `k` -/
theorem tag_at {i : UInt64} {a : W} {r : W} (h : splitTok (t.drop i.toNat) = some (a, r)) (h4 : a.head? = some (bget t i)) {k : UInt64} (h5 : k ≠ 5) (h14 : k ≠ 14) :
    a = [k] ↔ bget t i = k := by
  constructor
  · rintro rfl; simpa using h4.symm
  · intro e
    rw [e] at h4
    match hl : t.drop i.toNat, h with
    | [], h => simp [splitTok] at h
    | x :: l, h =>
      have hh := splitTok_app h
      have : x = k := by cases a <;> simp_all
      subst this
      simp only [splitTok, h5, h14, ite_false, Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
theorem nil_at {i : UInt64} (h : ¬ i.toNat < t.length) : t.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
theorem head55 {e : UInt64} : ((t.drop e.toNat).head? = some 55) ↔ (bget t e = 55) := headDrop (by decide)

theorem t272_ok (L : t.length < 16777216) : ∀ (n f : Nat) (i : UInt64), i.toNat ≤ t.length → t.length - i.toNat < n → t.length - i.toNat < f →
    (t272 n t i = 1 ↔ noPrj f (t.drop i.toNat) = true)
  | 0, _, _, _, h, _ => by omega
  | _ + 1, 0, _, _, _, h => by omega
  | n + 1, f + 1, i, hi, h1, h2 => by
    simp only [t272]
    by_cases hl : i.toNat < t.length
    · rw [ite_eq_left ((lt_bsize L).2 hl)]
      have hne : ∃ x l, t.drop i.toNat = x :: l := ⟨_, _, drop_cons' hl⟩
      rcases tok0 L hl with ⟨h0, a⟩ | ⟨h0, a1, a2, a3, a4⟩
      · obtain ⟨x, l, e⟩ := hne; rw [e] at a ⊢; simp [h0, noPrj, a]
      have ih := t272_ok L n f (t0 t i) a2 (by omega) (by omega)
      have c := tag_at a3 a4 (k := 7) (by decide) (by decide)
      have : noPrj (f + 1) (t.drop i.toNat) = (!(slice t i.toNat (t0 t i).toNat == [7] && (t.drop (t0 t i).toNat).head? == some 55) && noPrj f (t.drop (t0 t i).toNat)) := by
        obtain ⟨x, l, e⟩ := hne; rw [e] at a3 ⊢; simp only [noPrj, a3]
      rw [this]
      simp only [beq_iff_eq, h0, ite_false]
      by_cases h7 : bget t i = 7
      · simp only [h7, ite_true, c.2 h7, beq_self_eq_true, Bool.true_and]
        by_cases h55 : bget t (t0 t i) = 55
        · simp [h55, head55.2 h55]
        · have : ((t.drop (t0 t i).toNat).head? == some 55) = false := by simpa using fun h => h55 (head55.1 h)
          simp only [h55, ite_false, this, Bool.not_false, Bool.true_and]; exact ih
      · have : (slice t i.toNat (t0 t i).toNat == [7]) = false := by simpa using fun h => h7 (c.1 h)
        simp only [h7, ite_false, this, Bool.false_and, Bool.not_false, Bool.true_and, show ¬ ((0 : UInt64) = 55) by decide]; exact ih
    · rw [ite_eq_right (fun h => hl ((lt_bsize L).1 h)), nil_at hl]; simp [noPrj]

/-- `t164`: the closing parenthesis -/
theorem t164_ok (L : t.length < 16777216) : ∀ (n f : Nat) (i d : UInt64), i.toNat ≤ t.length → t.length - i.toNat < n → t.length - i.toNat < f →
    d.toNat + (t.length - i.toNat) < 2 ^ 62 →
    match close f (t.drop i.toNat) d.toNat with
    | none => t164 n t i d = 0
    | some r => t164 n t i d ≠ 0 ∧ i.toNat < (t164 n t i d).toNat ∧ (t164 n t i d).toNat ≤ t.length ∧ r = t.drop (t164 n t i d).toNat
  | 0, _, _, _, _, h, _, _ => by omega
  | _ + 1, 0, _, _, _, _, h, _ => by omega
  | n + 1, f + 1, i, d, hi, h1, h2, h3 => by
    simp only [t164]
    by_cases hl : i.toNat < t.length
    · rw [ite_eq_left ((lt_bsize L).2 hl)]
      rcases tok0 L hl with ⟨h0, a⟩ | ⟨h0, a1, a2, a3, a4⟩
      · simp [close, a, h0]
      simp only [close, a3, Option.bind_some, beq_iff_eq, h0, ite_false, tag_at a3 a4 (k := 6) (by decide) (by decide), tag_at a3 a4 (k := 7) (by decide) (by decide)]
      have ih := fun d hd => t164_ok L n f (t0 t i) d a2 (by omega) (by omega) hd
      have w : ∀ {X : Option W} {y : UInt64}, (match X with | none => y = 0 | some r => y ≠ 0 ∧ (t0 t i).toNat < y.toNat ∧ y.toNat ≤ t.length ∧ r = t.drop y.toNat) →
          (match X with | none => y = 0 | some r => y ≠ 0 ∧ i.toNat < y.toNat ∧ y.toNat ≤ t.length ∧ r = t.drop y.toNat) := by
        intro X y h; cases X with
        | none => exact h
        | some r => exact ⟨h.1, by have := h.2.1; omega, h.2.2⟩
      by_cases h6 : bget t i = 6
      · simp only [h6, ite_true]
        have e : (d + 1).toNat = d.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
        have := ih (d + 1) (by omega); rw [e] at this; exact w this
      · simp only [h6, ite_false]
        by_cases h7 : bget t i = 7
        · simp only [h7, ite_true, ← UInt64.toNat_inj, UInt64.toNat_zero]
          by_cases hd : d.toNat = 0
          · simp only [hd, ite_true]; exact ⟨by omega, a1, a2, trivial⟩
          · simp only [hd, ite_false]
            have e : (d - 1).toNat = d.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))
            have := ih (d - 1) (by omega); rw [e] at this
            have := w this; simpa only [← UInt64.toNat_inj, UInt64.toNat_zero, ne_eq] using this
        · simp only [h7, ite_false]; exact w (ih d (by omega))
    · rw [ite_eq_right (fun h => hl ((lt_bsize L).1 h)), nil_at hl]; simp [close, splitTok]

/-- `t200` on a name without a dot: the names are equal -/
theorem t200_eq (L : t.length < 16777216) : ∀ (n : Nat) (i b : UInt64) (m r mb rb : W), t.length - b.toNat < n → 0 < i.toNat →
    identTok (t.drop i.toNat) = some (m, r) → identTok (t.drop b.toNat) = some (mb, rb) → (pieces m).length = 1 → (t200 n t i b = 0 ↔ mb ≠ m)
  | 0, _, _, _, _, _, _, hn, _, _, _, _ => by omega
  | n + 1, i, b, m, r, mb, rb, hn, hi, H, Hb, hp => by
    obtain ⟨li, A⟩ := name_cases L H; obtain ⟨lb, B⟩ := name_cases L Hb
    simp only [t200]
    rcases B with ⟨b0, rfl⟩ | ⟨y, mb', b1, b2, rfl, b3, b4, b5⟩
    · rcases A with ⟨i0, rfl⟩ | ⟨x, m', i1, i2, rfl, i3, i4, i5⟩
      · simp only [b0, i0, beq_self_eq_true, ite_true, ne_eq, not_true_eq_false, iff_false]; intro h; rw [h] at hi; simp at hi
      · have : x ≠ 46 := by rintro rfl; rw [pieces_dot] at hp; exact pieces_ne m' (by simpa using hp)
        simp [b0, i1, i2, this]
    · rcases A with ⟨i0, rfl⟩ | ⟨x, m', i1, i2, rfl, i3, i4, i5⟩
      · simp [b1, i0]
      · have hx : x ≠ 46 := by rintro rfl; rw [pieces_dot] at hp; exact pieces_ne m' (by simpa using hp)
        obtain ⟨p, ps, e1, e2⟩ := pieces_ch hx m'
        have hp' : (pieces m').length = 1 := by rw [e2] at hp; rw [e1]; simpa using hp
        simp only [b1, i1, i2, b2, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false, beq_iff_eq]
        by_cases e : x = y
        · subst e; simp only [ite_true]
          rw [t200_eq L n (i + 2) (b + 2) m' r mb' rb (by omega) (by omega) i5 b5 hp']; simp
        · simp only [e, ite_false, true_iff]; intro h; injection h with _ h; injection h with h _; exact e h.symm

/-- `t165`: behind the first `def` of a name -/
theorem t165_ok (L : t.length < 16777216) {b : UInt64} {m r : W} (hb0 : 0 < b.toNat) (hb : identTok (t.drop b.toNat) = some (m, r)) (hp : (pieces m).length = 1) :
    ∀ (n f : Nat) (i : UInt64), i.toNat ≤ t.length → t.length - i.toNat < n → t.length - i.toNat < f →
    match aft (14 :: m) f (t.drop i.toNat) with
    | none => t165 n t i b = 0
    | some r => t165 n t i b ≠ 0 ∧ (t165 n t i b).toNat ≤ t.length ∧ r = t.drop (t165 n t i b).toNat
  | 0, _, _, _, h, _ => by omega
  | _ + 1, 0, _, _, _, h => by omega
  | n + 1, f + 1, i, hi, h1, h2 => by
    simp only [t165]
    by_cases hl : i.toNat < t.length
    · rw [ite_eq_left ((lt_bsize L).2 hl)]
      rcases tok0 L hl with ⟨h0, a⟩ | ⟨h0, a1, a2, a3, a4⟩
      · simp [aft, a, h0]
      have ih := t165_ok L hb0 hb hp n f (t0 t i) a2 (by omega) (by omega)
      simp only [aft, a3, Option.bind_some, beq_iff_eq, h0, ite_false, tag_at a3 a4 (k := 1) (by decide) (by decide)]
      by_cases k1 : bget t i = 1
      · simp only [k1, ite_true]
        by_cases k2 : bget t (t0 t i) = 14
        · simp only [k2, ite_true]
          rcases name_okL L k2 with ⟨c1, c2⟩ | ⟨c1, c2, c3, c4, mb, c5, c6, c7⟩
          · simp only [c1, c2, ite_true]; exact ih
          · simp only [c1, c5, ite_false]
            have T := t200_eq L 16777216 b (t0 t i + 1) m r mb _ (by omega) hb0 hb c7 hp
            by_cases e : mb = m
            · subst e; rw [ite_eq_right (fun h => T.1 h rfl), ite_eq_left rfl]; exact ⟨c1, c3, rfl⟩
            · rw [ite_eq_left (T.2 e), ite_eq_right (by simpa using e)]; exact ih
        · simp only [k2, ite_false, ite_true, name_no k2]; exact ih
      · simp only [k1, ite_false, ite_true]; exact ih
    · rw [ite_eq_right (fun h => hl ((lt_bsize L).1 h)), nil_at hl]; simp [aft, splitTok]

/-- the token `w` is at `l`; 0: none -/
def TokAt (t : Buf) (l : UInt64) (w : W) : Prop := (l = 0 ∧ w = []) ∨ (l ≠ 0 ∧ l.toNat < t.length ∧ t0 t l ≠ 0 ∧ w = slice t l.toNat (t0 t l).toNat)
/-- `t166`: the token before the first `:=` or `|` -/
theorem t166_ok (L : t.length < 16777216) : ∀ (n f : Nat) (i l : UInt64) (w : W), i.toNat ≤ t.length → 0 < i.toNat → t.length - i.toNat < n → t.length - i.toNat < f →
    TokAt t l w → match lastTy f w (t.drop i.toNat) with
    | none => t166 n t i l = 0
    | some a => TokAt t (t166 n t i l) a
  | 0, _, _, _, _, _, _, h, _, _ => by omega
  | _ + 1, 0, _, _, _, _, _, _, h, _ => by omega
  | n + 1, f + 1, i, l, w, hi, hp, h1, h2, hw => by
    simp only [t166]
    by_cases hl : i.toNat < t.length
    · rw [ite_eq_left ((lt_bsize L).2 hl)]
      rcases tok0 L hl with ⟨h0, a⟩ | ⟨h0, a1, a2, a3, a4⟩
      · simp [lastTy, a, h0]
      have ih := t166_ok L n f (t0 t i) i _ a2 (by omega) (by omega) (by omega) (.inr ⟨by rintro rfl; simp at hp, hl, h0, rfl⟩)
      simp only [lastTy, a3, Option.bind_some, beq_iff_eq, h0, ite_false, tag_at a3 a4 (k := 9) (by decide) (by decide), tag_at a3 a4 (k := 18) (by decide) (by decide)]
      by_cases k1 : bget t i = 9
      · simp only [k1, ite_true, true_or]; exact hw
      · by_cases k2 : bget t i = 18
        · simp only [k2, or_true, ite_true, show ¬ ((18 : UInt64) = 9) by decide, ite_false]; exact hw
        · simp only [k1, k2, or_self, ite_false]; exact ih
    · rw [ite_eq_right (fun h => hl ((lt_bsize L).1 h)), nil_at hl]; simp [lastTy, splitTok]

/-- a name token at `p` -/
def NameAt (t : Buf) (p : UInt64) (w : W) : Prop := bget t p = 14 ∧ t0 t p ≠ 0 ∧ (p + 1).toNat = p.toNat + 1 ∧ p.toNat < (t0 t p).toNat ∧ (t0 t p).toNat ≤ t.length ∧
  w = slice t p.toNat (t0 t p).toNat ∧ ∃ m, w = 14 :: m ∧ identTok (t.drop (p + 1).toNat) = some (m, t.drop (t0 t p).toNat)
/-- the first token as a name -/
theorem name_at (L : t.length < 16777216) (i : UInt64) :
    match name (t.drop i.toNat) with
    | none => bget t i ≠ 14 ∨ t0 t i = 0
    | some (w, r) => NameAt t i w ∧ r = t.drop (t0 t i).toNat := by
  by_cases h : bget t i = 14
  · rcases name_okL L h with ⟨c1, c2⟩ | ⟨c1, c2, c3, c4, m, c5, c6, c7⟩
    · rw [c2]; exact .inr c1
    · rw [c5]; exact ⟨⟨h, c1, c4, by omega, c3, c6.symm, m, rfl, c7⟩, rfl⟩
  · rw [name_no h]; exact .inl h

/-- `t167`: the guess -/
theorem t167_ok (L : t.length < 16777216) (i : UInt64) (hi : 0 < i.toNat) : match guess t (t.drop i.toNat) with
    | none => t167 t i = 0
    | some w => t167 t i ≠ 0 ∧ NameAt t (t167 t i) w := by
  have N := name_at L i
  unfold guess t167
  cases e : name (t.drop i.toNat) with
  | none =>
    rw [e] at N; simp only at N; simp only [Option.bind_none, beq_iff_eq]
    split
    · rcases N with N | N
      · exact absurd ‹_› N
      · rw [ite_eq_left N]
    · rfl
  | some wr =>
    obtain ⟨w, r⟩ := wr
    rw [e] at N; simp only at N; obtain ⟨N, -⟩ := N
    have N' := N
    obtain ⟨n1, n2, n3, n4, n5, n6, m, rfl, n7⟩ := N
    simp only [Option.bind_some, n1, n2, beq_iff_eq, ite_true, ite_false, List.tail_cons]
    have i0 : i ≠ 0 := by rintro rfl; simp at hi
    rw [t201_ok L 16777216 (i + 1) m _ (by omega) n7]
    rcases hp : pieces m with _ | ⟨p, _ | ⟨p2, ps⟩⟩
    · exact absurd hp (pieces_ne m)
    · simp only [List.length_cons, List.length_nil, Nat.zero_add, ite_true, show ¬ ((1 : UInt64) = 0) by decide, ite_false]
      have A := t165_ok L (b := i + 1) (by omega) n7 (by rw [hp]; rfl) 16777216 (t.length + 1) 0 (by simp) (by simp; omega) (by simp)
      simp only [UInt64.toNat_zero, List.drop_zero] at A
      cases e2 : aft (14 :: m) (t.length + 1) t with
      | none => rw [e2] at A; simp only at A; simp [A]
      | some r2 =>
        rw [e2] at A; simp only at A; obtain ⟨A1, A2, rfl⟩ := A
        have A3 : 0 < (t165 16777216 t 0 (i + 1)).toNat := Nat.pos_of_ne_zero fun h => A1 (UInt64.toNat_inj.1 h)
        have B := t166_ok L 16777216 (t.length + 1) _ 0 [] A2 A3 (by omega) (by omega) (.inl ⟨rfl, rfl⟩)
        simp only [A1, ite_false, Option.bind_some]
        generalize t166 16777216 t (t165 16777216 t 0 (i + 1)) 0 = l at B ⊢
        cases e3 : lastTy (t.length + 1) [] (t.drop (t165 16777216 t 0 (i + 1)).toNat) with
        | none => rw [e3] at B; simp only at B; simp [B]
        | some a =>
          rw [e3] at B; simp only at B
          rcases B with ⟨rfl, rfl⟩ | ⟨b1, b2, b3, rfl⟩
          · simp
          · have hh : (slice t l.toNat (t0 t l).toNat).head? = some (bget t l) := by
              rcases tok0 L b2 with ⟨h0, -⟩ | ⟨-, -, -, -, a4⟩
              · exact absurd h0 b3
              · exact a4
            simp only [Option.bind_some, b1, ite_false, hh, Option.some.injEq]
            by_cases h14 : bget t l = 14
            · simp only [h14, ite_true]
              have M := name_at L l
              rcases name_okL L h14 with ⟨c1, -⟩ | ⟨-, -, -, -, m2, c5, c6, -⟩
              · exact absurd c1 b3
              · rw [c5] at M; rw [c6]; exact ⟨b1, M.1⟩
            · simp [h14]
    · simp only [List.length_cons, show ¬ (ps.length + 1 + 1 = 1) by omega, ite_false, ite_true]
      exact ⟨i0, N'⟩

/-- the packed name `toUInt8` -/
theorem u8_at (L : t.length < 16777216) {i : UInt64} (hi : i.toNat < t.length) (h14 : bget t i = 14) (h0 : t0 t i ≠ 0) :
    (t284 7 t (i + 1) 15890615721357172 == 1) = true ↔ U8 = slice t i.toNat (t0 t i).toNat := by
  have a := FunSpec.at_tok t i L hi h0
  have e1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
  have ch : (14 : UInt64) :: LstSpec.chars 7 15890615721357172 = U8 := by decide
  have dr : t.drop i.toNat = 14 :: t.drop (i + 1).toNat := by rw [drop_cons' hi, ← BufL.bget_eq_getD, h14, e1]
  rw [LstSpec.t284_eq L 7 (i + 1) _ (by omega), List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨r, hr⟩
    have : t.drop i.toNat = U8 ++ r := by rw [dr, ← hr, ← ch]; rfl
    have sp := a.sp; rw [this] at sp
    have : splitTok (U8 ++ r) = some (U8, r) := by simp [splitTok, identTok, U8]
    rw [this] at sp; injection sp with sp; injection sp
  · intro h
    have : U8 <+: t.drop i.toNat := by rw [h]; unfold slice; exact List.take_prefix _ _
    rw [dr, ← ch] at this; exact (List.cons_prefix_cons.1 this).2
theorem u64_at (L : t.length < 16777216) {i : UInt64} (hi : i.toNat < t.length) (h14 : bget t i = 14) (h0 : t0 t i ≠ 0) :
    (t284 8 t (i + 1) 3762322555740188532 == 1) = true ↔ U64 = slice t i.toNat (t0 t i).toNat := by
  have a := FunSpec.at_tok t i L hi h0
  have e1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
  have ch : (14 : UInt64) :: LstSpec.chars 8 3762322555740188532 = U64 := by decide
  have dr : t.drop i.toNat = 14 :: t.drop (i + 1).toNat := by rw [drop_cons' hi, ← BufL.bget_eq_getD, h14, e1]
  rw [LstSpec.t284_eq L 8 (i + 1) _ (by omega), List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨r, hr⟩
    have : t.drop i.toNat = U64 ++ r := by rw [dr, ← hr, ← ch]; rfl
    have sp := a.sp; rw [this] at sp
    have : splitTok (U64 ++ r) = some (U64, r) := by simp [splitTok, identTok, U64]
    rw [this] at sp; injection sp with sp; injection sp
  · intro h
    have : U64 <+: t.drop i.toNat := by rw [h]; unfold slice; exact List.take_prefix _ _
    rw [dr, ← ch] at this; exact (List.cons_prefix_cons.1 this).2
theorem u32_at (L : t.length < 16777216) {i : UInt64} (hi : i.toNat < t.length) (h14 : bget t i = 14) (h0 : t0 t i ≠ 0) :
    (t284 8 t (i + 1) 3617362942734200692 == 1) = true ↔ U32 = slice t i.toNat (t0 t i).toNat := by
  have a := FunSpec.at_tok t i L hi h0
  have e1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
  have ch : (14 : UInt64) :: LstSpec.chars 8 3617362942734200692 = U32 := by decide
  have dr : t.drop i.toNat = 14 :: t.drop (i + 1).toNat := by rw [drop_cons' hi, ← BufL.bget_eq_getD, h14, e1]
  rw [LstSpec.t284_eq L 8 (i + 1) _ (by omega), List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨r, hr⟩
    have : t.drop i.toNat = U32 ++ r := by rw [dr, ← hr, ← ch]; rfl
    have sp := a.sp; rw [this] at sp
    have : splitTok (U32 ++ r) = some (U32, r) := by simp [splitTok, identTok, U32]
    rw [this] at sp; injection sp with sp; injection sp
  · intro h
    have : U32 <+: t.drop i.toNat := by rw [h]; unfold slice; exact List.take_prefix _ _
    rw [dr, ← ch] at this; exact (List.cons_prefix_cons.1 this).2

/-- `t168`: the name `@T@x` -/
theorem t168_ok (L : t.length < 16777216) {i j : UInt64} {w x : W} (hi : NameAt t i w) (hj : NameAt t j x) (o : W) : t168 t i j o = o ++ pn w x := by
  obtain ⟨-, -, i3, i4, i5, -, m, rfl, i7⟩ := hi
  obtain ⟨-, -, j3, j4, j5, -, mx, rfl, j7⟩ := hj
  rcases hp : pieces m with _ | ⟨p, ps⟩
  · exact absurd hp (pieces_ne m)
  obtain ⟨E1, E2, E3⟩ := t263_ok L 16777216 (i + 1) m _ p ps (by omega) (by omega) i7 hp
  have E4 := E1.2.1
  unfold t168 pn base
  rw [t207_eq L 16777216 (j + 1) mx _ _ (by omega) j7, t6_eq _ t _ _ _ L (by omega) E2 (by omega)]
  simp only [List.tail_cons, hp, List.headD_cons, E3, List.cons_append, List.drop_succ_cons, List.drop_zero, List.dropLast_concat, bpush, List.append_assoc]
  rw [ident_last j7]; simp

theorem t260_1 (o : W) : t260 6 281479808818182 o = o ++ [6, 14, 1, 36, 0, 8] := by simp [t260, bpush]
theorem t260_2 (o : W) : t260 6 1618554667670537 o = o ++ [9, 14, 1, 36, 1, 46] := by simp [t260, bpush]
theorem ident_last' {l m r : W} (h : identTok l = some (m, r)) (w : W) : m.dropLast ++ 0 :: w = m ++ w := by
  have := ident_last h; conv => rhs; rw [← this]
  simp
theorem slice_cut {t : Buf} {i e b : Nat} (h1 : i ≤ e) (h2 : e ≤ b) : slice t i b = slice t i e ++ slice t e b := by
  unfold slice
  rw [show b - i = (e - i) + (b - e) by omega, List.take_add, List.drop_drop]
  congr 3; omega
theorem ident_len : ∀ {l m r : W}, identTok l = some (m, r) → l.length = m.length + r.length := by
  intro l
  induction l using identTok.induct with
  | case1 r => intro m r' h; simp [identTok] at h; rw [← h.1, ← h.2]; simp; omega
  | case2 b l ih =>
    intro m r h; rcases ident_cases h with ⟨_, h⟩ | ⟨b', l', m', h2, rfl, h3⟩
    · simp at h
    · injection h2 with _ h2; injection h2 with h2 h4; subst h2 h4; have := ih h3; simp; omega
  | case3 l h1 h2 => intro m r h; unfold identTok at h; split at h <;> simp_all
theorem splitTok_len {ts a r : W} (h : splitTok ts = some (a, r)) : ts.length = a.length + r.length := by rw [splitTok_app h, List.length_append]
/-- `t368`: a field's type -/
theorem t368_ok (L : t.length < 16777216) {i : UInt64} (hi : i.toNat < t.length) : (t368 t i = 0 ∧ fty (t.drop i.toNat) = none) ∨
    (t368 t i ≠ 0 ∧ i.toNat < (t368 t i).toNat ∧ (t368 t i).toNat ≤ t.length ∧ fty (t.drop i.toNat) = some (slice t i.toNat (t368 t i).toNat, t.drop (t368 t i).toNat)) := by
  have two : ∀ {e : UInt64} {R : Option (W × W)}, e = (if t0 t i < bsize t then t0 t (t0 t i) else 0) → i.toNat < (t0 t i).toNat → R = (splitTok (t.drop (t0 t i).toNat)).map (fun (b, r1) => (slice t i.toNat (t0 t i).toNat ++ b, r1)) →
      (e = 0 ∧ R = none) ∨ (e ≠ 0 ∧ i.toNat < e.toNat ∧ e.toNat ≤ t.length ∧ R = some (slice t i.toNat e.toNat, t.drop e.toNat)) := by
    rintro _ _ rfl a1 rfl
    by_cases hj : (t0 t i).toNat < t.length
    · rw [ite_eq_left ((lt_bsize L).2 hj)]
      rcases tok0 L hj with ⟨k0, b⟩ | ⟨k0, b1, b2, b3, -⟩
      · exact .inl ⟨k0, by simp [b]⟩
      · exact .inr ⟨k0, by omega, b2, by rw [b3, Option.map_some, slice_cut (t := t) (Nat.le_of_lt a1) (Nat.le_of_lt b1)]⟩
    · rw [ite_eq_right (fun h => hj ((lt_bsize L).1 h)), nil_at hj]; exact .inl ⟨rfl, by simp [splitTok]⟩
  unfold t368 fty
  rcases tok0 L hi with ⟨h0, a⟩ | ⟨h0, a1, a2, a3, a4⟩
  · exact .inl ⟨by simp [h0], by simp [a]⟩
  rw [a3, Option.bind_some]
  simp only [tag_at a3 a4 (k := 37) (by decide) (by decide), tag_at a3 a4 (k := 121) (by decide) (by decide)]
  by_cases h1 : bget t i = 37
  · exact two (by simp [h0, h1]) a1 (by simp [h1])
  by_cases h2 : bget t i = 121
  · exact two (by simp [h0, h2]) a1 (by simp [h2])
  · have one : ∀ {e : UInt64} {R : Option (W × W)}, e = t0 t i → R = some (slice t i.toNat (t0 t i).toNat, t.drop (t0 t i).toNat) →
        (e = 0 ∧ R = none) ∨ (e ≠ 0 ∧ i.toNat < e.toNat ∧ e.toNat ≤ t.length ∧ R = some (slice t i.toNat e.toNat, t.drop e.toNat)) := by
      rintro _ _ rfl rfl; exact .inr ⟨h0, a1, a2, rfl⟩
    exact one (by simp [h1, h2]) (by simp [h1, h2])
theorem fty_len {l U r : W} (h : fty l = some (U, r)) : l.length = U.length + r.length := by
  simp only [fty, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨a, r0, h1, h⟩ := h
  have l1 := splitTok_len h1
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨b, r1, h2, rfl, rfl⟩ := h
    have := splitTok_len h2; rw [List.length_append]; omega
  · cases h; exact l1
/-- `t270`, `t271`: the fields of a declaration and their defs -/
theorem flds_ok (L : t.length < 16777216) {x y : UInt64} {T : W} (hx : NameAt t x T) (hy : y = t0 t x) : ∀ (n f : Nat) (i : UInt64), i.toNat ≤ t.length → t.length - i.toNat < n →
    t.length - i.toNat < f → i.toNat ≤ (t270 n t i).toNat ∧ (t270 n t i).toNat ≤ t.length ∧ ∃ d, flds T f (t.drop i.toNat) = (slice t i.toNat (t270 n t i).toNat, d, t.drop (t270 n t i).toNat) ∧
      ∀ k o, t.length - i.toNat < k → t271 k t x y i (t270 n t i) o = o ++ d
  | 0, _, _, _, h, _ => by omega
  | _ + 1, 0, _, _, _, h => by omega
  | n + 1, f + 1, i, hi, h1, h2 => by
    have nl : ¬ i < i := by rw [UInt64.lt_iff_toNat_lt]; omega
    have stop : i.toNat ≤ i.toNat ∧ i.toNat ≤ t.length ∧ ∃ d, (([], [], t.drop i.toNat) : W × W × W) = (slice t i.toNat i.toNat, d, t.drop i.toNat) ∧
        ∀ k o, t.length - i.toNat < k → t271 k t x y i i o = o ++ d :=
      ⟨Nat.le_refl _, hi, [], by simp [slice], fun k o hk => by obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; simp [t271, nl]⟩
    have N := name_at L i
    simp only [t270, flds, beq_iff_eq]
    cases e : name (t.drop i.toNat) with
    | none =>
      rw [e] at N; simp only at N
      have : ¬ (if bget t i = 14 then if t0 t i = 0 then 0 else bget t (t0 t i) else 0) = 8 := by rcases N with N | N <;> simp [N]
      simp only [this, ite_false]; exact stop
    | some wr =>
      obtain ⟨w, r⟩ := wr
      rw [e] at N; simp only at N; obtain ⟨N, rfl⟩ := N
      have N' := N
      obtain ⟨n1, n2, n3, n4, n5, n6, m, hm, n7⟩ := N
      simp only [n1, n2, ite_true, ite_false]
      by_cases h8 : bget t (t0 t i) = 8
      · have jl : (t0 t i).toNat < t.length := pos_lt (by rw [h8]; decide)
        have j1 : (t0 t i + 1).toNat = (t0 t i).toNat + 1 := add1 (by omega)
        have dj : t.drop (t0 t i).toNat = 8 :: t.drop (t0 t i + 1).toNat := by rw [drop_cons' jl, ← BufL.bget_eq_getD, h8, j1]
        simp only [h8, ite_true, dj]
        by_cases hk : (t0 t i + 1).toNat < t.length
        · rw [ite_eq_left ((lt_bsize L).2 hk)]
          rcases t368_ok L hk with ⟨h0, a⟩ | ⟨h0, a1, a2, a3⟩
          · simp only [a, h0, ite_true]; exact stop
          simp only [a3, h0, ite_false]
          obtain ⟨I1, I2, d, I3, I4⟩ := flds_ok L hx hy n f (t368 t (t0 t i + 1)) a2 (by omega) (by omega)
          generalize t270 n t (t368 t (t0 t i + 1)) = z at I1 I2 I3 I4 ⊢
          refine ⟨by omega, I2, pdef T w (slice t (t0 t i + 1).toNat (t368 t (t0 t i + 1)).toNat) ++ d, ?_, fun k o hk' => ?_⟩
          · have s1 : slice t (t0 t i).toNat (t0 t i + 1).toNat = [8] := by simp only [slice, dj, j1, Nat.add_sub_cancel_left]; rfl
            rw [I3, slice_cut (t := t) (i := i.toNat) (e := (t0 t i).toNat) (by omega) (by omega : _ ≤ z.toNat), slice_cut (t := t) (i := (t0 t i).toNat) (e := (t0 t i + 1).toNat) (by omega) (by omega : _ ≤ z.toNat),
              slice_cut (t := t) (i := (t0 t i + 1).toNat) (e := (t368 t (t0 t i + 1)).toNat) (by omega) I1, s1, n6]; simp
          · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            have lt : i < z := UInt64.lt_iff_toNat_lt.2 (by omega)
            have hx' := hx
            obtain ⟨x1, x2, x3, x4, x5, x6, -⟩ := hx'
            simp only [t271, lt, ite_true]
            rw [I4 k _ (by omega), t6_eq _ t (t0 t i + 1) _ _ L a2 (by omega) (by omega), hy, t6_eq _ t x _ _ L x5 (by omega) (by omega), t168_ok L hx N', ← x6,
              t207_eq L 16777216 (i + 1) m _ _ (by omega) n7]
            simp only [pdef, hm, bpush, List.drop_succ_cons, List.drop_zero, List.append_assoc]
            rw [t260_1, t260_2]; simp only [List.append_assoc, List.cons_append, List.nil_append]; rw [ident_last' n7]
        · rw [ite_eq_right (fun h => hk ((lt_bsize L).1 h)), nil_at hk]; simp only [fty, splitTok, Option.bind_none]; exact stop
      · have : ∀ r', t.drop (t0 t i).toNat ≠ 8 :: r' := fun r' h => h8 ((headDrop (by decide)).1 (by rw [h]; rfl))
        simp only [h8, ite_false]
        split
        · rename_i x r h; injection h with h; injection h with _ h; exact absurd h (this r)
        · exact stop

/-- `t169`: the rewrite -/
theorem t169_ok (L : t.length < 16777216) : ∀ (n f : Nat) (i : UInt64) (o : W), i.toNat ≤ t.length → t.length - i.toNat < n → t.length - i.toNat < f →
    t169 n t i o ≠ [] → ∃ r, go t f (t.drop i.toNat) = some r ∧ t169 n t i o = o ++ r
  | 0, _, _, _, _, h, _, _ => by omega
  | _ + 1, 0, _, _, _, _, h, _ => by omega
  | n + 1, f + 1, i, o, hi, h1, h2, h => by
    have nb : ¬ (bnew ≠ []) := by simp [bnew]
    simp only [t169] at h ⊢
    by_cases hl : i.toNat < t.length
    · rw [ite_eq_left ((lt_bsize L).2 hl)] at h ⊢
      have hne : t.drop i.toNat ≠ [] := by intro e; have := congrArg List.length e; simp at this; omega
      rcases tok0 L hl with ⟨h0, a⟩ | ⟨h0, a1, a2, a3, a4⟩
      · rw [ite_eq_left (bt h0)] at h; exact absurd h nb
      rw [ite_eq_right (bn h0)] at h ⊢
      have ih := fun j o (h1 : (t0 t i).toNat ≤ j.toNat) (h2 : j.toNat ≤ t.length) h => t169_ok L n f j o h2 (by omega) (by omega) h
      simp only [go, hne, ite_false, a3, Option.bind_some, tag_at a3 a4 (k := 6) (by decide) (by decide), tag_at a3 a4 (k := 7) (by decide) (by decide),
        tag_at a3 a4 (k := STR) (by decide) (by decide), head55]
      by_cases h7 : bget t i = 7 ∧ bget t (t0 t i) = 55
      · have jl : (t0 t i).toNat < t.length := pos_lt (by rw [h7.2]; decide)
        have j1 : (t0 t i + 1).toNat = (t0 t i).toNat + 1 := add1 (by omega)
        have c : ((if (bget t i == 7) = true then bget t (t0 t i) else 0) == 55) = true := by simp [h7]
        rw [ite_eq_left c] at h ⊢
        have N := name_at L (t0 t i + 1)
        rw [ite_eq_left h7, show (t.drop (t0 t i).toNat).tail = t.drop (t0 t i + 1).toNat by rw [List.tail_drop, j1]]
        by_cases k14 : bget t (t0 t i + 1) = 14
        · rw [ite_eq_left (bt k14)] at h ⊢
          by_cases k0 : t0 t (t0 t i + 1) = 0
          · rw [ite_eq_left (bt k0)] at h; exact absurd h nb
          rw [ite_eq_right (bn k0)] at h ⊢
          cases e : name (t.drop (t0 t i + 1).toNat) with
          | none => rw [e] at N; simp only at N; rcases N with N | N <;> contradiction
          | some wr =>
            obtain ⟨w, r⟩ := wr
            rw [e] at N; simp only at N; obtain ⟨⟨-, -, -, n4, n5, -⟩, rfl⟩ := N
            obtain ⟨r, g1, g2⟩ := ih _ _ (by omega) n5 h
            exact ⟨[7, 7] ++ r, by simp only [Option.bind_some, g1, Option.map_some], by rw [g2]; simp [bpush]⟩
        · rw [ite_eq_right (bn k14)] at h; exact absurd h nb
      have c : ¬ ((if (bget t i == 7) = true then bget t (t0 t i) else 0) == 55) = true := by
        simp only [beq_iff_eq]; split
        · rename_i e; exact fun x => h7 ⟨e, x⟩
        · decide
      rw [ite_eq_right c] at h ⊢
      rw [ite_eq_right h7]
      by_cases h6 : bget t i = 6
      · rw [ite_eq_left (bt h6)] at h ⊢
        rw [ite_eq_left h6]
        have C := t164_ok L 16777216 ((t.drop (t0 t i).toNat).length + 1) (t0 t i) 0 a2 (by omega) (by simp) (by simp; omega)
        simp only [UInt64.toNat_zero] at C
        have plain : t169 n t (t0 t i) (bpush o 6) ≠ [] → ∃ r, (go t f (t.drop (t0 t i).toNat)).map (6 :: ·) = some r ∧ t169 n t (t0 t i) (bpush o 6) = o ++ r := fun h => by
          obtain ⟨r, g1, g2⟩ := ih _ _ (Nat.le_refl _) a2 h
          exact ⟨6 :: r, by rw [g1]; rfl, by rw [g2]; simp [bpush]⟩
        generalize t164 16777216 t (t0 t i) 0 = e at C h ⊢
        cases ec : close ((t.drop (t0 t i).toNat).length + 1) (t.drop (t0 t i).toNat) 0 with
        | none =>
          rw [ec] at C; simp only at C
          rw [ite_eq_right (by simp [C])] at h ⊢; exact plain h
        | some r1 =>
          rw [ec] at C; simp only at C; obtain ⟨C1, C2, C3, rfl⟩ := C
          simp only [beq_iff_eq, C1, ite_false] at h ⊢
          by_cases h55 : bget t e = 55
          · have el : e.toNat < t.length := pos_lt (by rw [h55]; decide)
            have e1 : (e + 1).toNat = e.toNat + 1 := add1 (by omega)
            have de : t.drop e.toNat = 55 :: t.drop (e + 1).toNat := by rw [drop_cons' el, ← BufL.bget_eq_getD, h55, e1]
            simp only [h55, ite_true, de] at h ⊢
            have N := name_at L (e + 1)
            have G := t167_ok L (t0 t i) (by omega)
            by_cases x0 : (if bget t (e + 1) = 14 then t0 t (e + 1) else 0) = 0
            · rw [ite_eq_left x0] at h; exact absurd h nb
            rw [ite_eq_right x0] at h ⊢
            have x14 : bget t (e + 1) = 14 := Classical.byContradiction fun c => x0 (by simp [c])
            simp only [x14, ite_true] at x0
            have cU : (t284 7 t (e + 2) 15890615721357172 == 1) = true ↔ U8 = slice t (e + 1).toNat (t0 t (e + 1)).toNat := by
              have u := u8_at L (i := e + 1) (pos_lt (by rw [x14]; decide)) x14 x0
              rwa [show e + 1 + 1 = e + 2 by rw [UInt64.add_assoc]; rfl] at u
            cases e3 : name (t.drop (e + 1).toNat) with
            | none => rw [e3] at N; simp only at N; exfalso; exact N.elim (fun N => N x14) (fun N => x0 N)
            | some wr =>
              obtain ⟨x, r⟩ := wr
              rw [e3] at N; simp only at N; obtain ⟨N, -⟩ := N
              by_cases hU : t284 7 t (e + 2) 15890615721357172 = 1
              · have hx : x = U8 := by rw [N.2.2.2.2.2.1]; exact (cU.1 (beq_iff_eq.2 hU)).symm
                rw [ite_eq_left hU] at h ⊢
                obtain ⟨r, g1, g2⟩ := ih _ _ (Nat.le_refl _) a2 h
                refine ⟨[6, 14, 1, 37, 1, 99, 0, 6] ++ r, ?_, ?_⟩
                · simp only [Option.bind_some, ite_eq_left hx, g1, Option.map_some]
                · generalize t169 n t (t0 t i) _ = Z at g2 ⊢
                  rw [g2, LstSpec.t280_eq]; simp only [bpush, List.append_assoc, List.cons_append, List.nil_append]
              have hx : x ≠ U8 := fun c => hU (beq_iff_eq.1 (cU.2 (by rw [← c]; exact N.2.2.2.2.2.1)))
              rw [ite_eq_right hU] at h ⊢
              have cV : (t284 8 t (e + 2) 3762322555740188532 == 1) = true ↔ U64 = slice t (e + 1).toNat (t0 t (e + 1)).toNat := by
                have u := u64_at L (i := e + 1) (pos_lt (by rw [x14]; decide)) x14 x0
                rwa [show e + 1 + 1 = e + 2 by rw [UInt64.add_assoc]; rfl] at u
              by_cases hV : t284 8 t (e + 2) 3762322555740188532 = 1
              · have hy : x = U64 := by rw [N.2.2.2.2.2.1]; exact (cV.1 (beq_iff_eq.2 hV)).symm
                rw [ite_eq_left hV] at h ⊢
                obtain ⟨r, g1, g2⟩ := ih _ _ (Nat.le_refl _) a2 h
                refine ⟨[6, 14, 1, 37, 1, 54, 0, 6] ++ r, ?_, ?_⟩
                · simp only [Option.bind_some, ite_eq_right hx, ite_eq_left hy, g1, Option.map_some]
                · generalize t169 n t (t0 t i) _ = Z at g2 ⊢
                  rw [g2, LstSpec.t280_eq]; simp only [bpush, List.append_assoc, List.cons_append, List.nil_append]
              have hy : x ≠ U64 := fun c => hV (beq_iff_eq.1 (cV.2 (by rw [← c]; exact N.2.2.2.2.2.1)))
              rw [ite_eq_right hV] at h ⊢
              have cW : (t284 8 t (e + 2) 3617362942734200692 == 1) = true ↔ U32 = slice t (e + 1).toNat (t0 t (e + 1)).toNat := by
                have u := u32_at L (i := e + 1) (pos_lt (by rw [x14]; decide)) x14 x0
                rwa [show e + 1 + 1 = e + 2 by rw [UInt64.add_assoc]; rfl] at u
              by_cases hW : t284 8 t (e + 2) 3617362942734200692 = 1
              · have hz : x = U32 := by rw [N.2.2.2.2.2.1]; exact (cW.1 (beq_iff_eq.2 hW)).symm
                rw [ite_eq_left hW] at h ⊢
                obtain ⟨r, g1, g2⟩ := ih _ _ (Nat.le_refl _) a2 h
                refine ⟨[6, 14, 1, 37, 1, 51, 0, 6] ++ r, ?_, ?_⟩
                · simp only [Option.bind_some, ite_eq_right hx, ite_eq_right hy, ite_eq_left hz, g1, Option.map_some]
                · generalize t169 n t (t0 t i) _ = Z at g2 ⊢
                  rw [g2, LstSpec.t280_eq]; simp only [bpush, List.append_assoc, List.cons_append, List.nil_append]
              have hz : x ≠ U32 := fun c => hW (beq_iff_eq.1 (cW.2 (by rw [← c]; exact N.2.2.2.2.2.1)))
              rw [ite_eq_right hW] at h ⊢
              by_cases p0 : t167 t (t0 t i) = 0
              · rw [ite_eq_left p0] at h; exact absurd h nb
              rw [ite_eq_right p0] at h ⊢
              cases e4 : guess t (t.drop (t0 t i).toNat) with
              | none => rw [e4] at G; exact absurd G p0
              | some T =>
                rw [e4] at G; simp only at G
                rw [t168_ok L G.2 N] at h ⊢
                obtain ⟨r, g1, g2⟩ := ih _ _ (Nat.le_refl _) a2 h
                exact ⟨[6] ++ pn T x ++ [6] ++ r, by simp only [Option.bind_some, ite_eq_right hx, ite_eq_right hy, ite_eq_right hz, g1, Option.map_some], by rw [g2]; simp [bpush]⟩
          · simp only [h55, ite_false] at h ⊢
            have : ∀ r', t.drop e.toNat ≠ 55 :: r' := fun r' h => h55 (head55.1 (by rw [h]; rfl))
            split
            · rename_i r' h'; injection h' with h'; exact absurd h' (this r')
            · exact plain h
      rw [ite_eq_right (bn h6)] at h ⊢
      rw [ite_eq_right h6]
      by_cases hs : bget t i = 105
      · rw [ite_eq_left (bt hs)] at h ⊢
        rw [ite_eq_left (show bget t i = STR from hs)]
        have N := name_at L (t0 t i)
        cases e : name (t.drop (t0 t i).toNat) with
        | none =>
          rw [e] at N; simp only at N
          rw [ite_eq_right (by rcases N with N | N <;> simp [N])] at h; exact absurd h nb
        | some wr =>
          obtain ⟨T, r⟩ := wr
          rw [e] at N; simp only at N; obtain ⟨N, rfl⟩ := N
          have N' := N
          obtain ⟨n1, n2, n3, n4, n5, n6, -⟩ := N
          simp only [n1, n2, beq_iff_eq, ite_true, ite_false] at h ⊢
          by_cases h88 : bget t (t0 t (t0 t i)) = 106
          · have kl : (t0 t (t0 t i)).toNat < t.length := pos_lt (by rw [h88]; decide)
            have k1 : (t0 t (t0 t i) + 1).toNat = (t0 t (t0 t i)).toNat + 1 := add1 (by omega)
            have dk : t.drop (t0 t (t0 t i)).toNat = 106 :: t.drop (t0 t (t0 t i) + 1).toNat := by rw [drop_cons' kl, ← BufL.bget_eq_getD, h88, k1]
            simp only [h88, ite_true, dk] at h ⊢
            obtain ⟨I1, I2, d, I3, I4⟩ := flds_ok L N' rfl 16777216 ((t.drop (t0 t (t0 t i) + 1).toNat).length + 1) (t0 t (t0 t i) + 1) (by omega) (by omega) (by simp)
            generalize t270 16777216 t (t0 t (t0 t i) + 1) = z at I1 I2 I3 I4 h ⊢
            rw [I4 16777216 _ (by omega), t6_eq _ t i z _ L I2 (by omega) (by omega)] at h ⊢
            obtain ⟨r, g1, g2⟩ := ih _ _ (by omega) I2 h
            simp only [I3, g1, Option.map_some]
            refine ⟨_, rfl, ?_⟩
            have s0 : slice t i.toNat (t0 t i).toNat = [105] := (tag_at a3 a4 (by decide) (by decide)).2 hs
            have s1 : slice t (t0 t (t0 t i)).toNat (t0 t (t0 t i) + 1).toNat = [106] := by simp only [slice, dk, k1, Nat.add_sub_cancel_left]; rfl
            rw [g2, slice_cut (t := t) (i := i.toNat) (e := (t0 t i).toNat) (by omega) (by omega : _ ≤ z.toNat), slice_cut (t := t) (i := (t0 t i).toNat) (e := (t0 t (t0 t i)).toNat) (by omega) (by omega : _ ≤ z.toNat),
              slice_cut (t := t) (i := (t0 t (t0 t i)).toNat) (e := (t0 t (t0 t i) + 1).toNat) (by omega) I1, s0, s1, ← n6]; simp [STR]
          · rw [ite_eq_right h88] at h; exact absurd h nb
      · rw [ite_eq_right (bn hs)] at h ⊢
        rw [ite_eq_right (show ¬ bget t i = STR from hs)]
        rw [t6_eq _ t _ _ _ L a2 (by omega) (by omega)] at h ⊢
        obtain ⟨r, g1, g2⟩ := ih _ _ (Nat.le_refl _) a2 h
        exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp⟩
    · rw [ite_eq_right (fun h => hl ((lt_bsize L).1 h))] at h ⊢
      exact ⟨[], by simp [go, nil_at hl], by simp⟩

/-! ### the length of the output -/
theorem name_len {ts a r : W} (h : name ts = some (a, r)) : ts.length = a.length + r.length := by
  unfold name at h; obtain ⟨⟨a', r'⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h; split at h
  · cases h; exact splitTok_len h1
  · cases h
theorem aft_len (n : W) : ∀ (f : Nat) {ts r : W}, aft n f ts = some r → r.length ≤ ts.length
  | 0, _, _, h => by simp [aft] at h
  | f + 1, ts, r, h => by
    simp only [aft, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨a, r1, h1, h⟩ := h
    have := splitTok_len h1
    split at h
    · rename_i m r2 h2
      split at h
      · cases h; split at h2
        · have := name_len h2; omega
        · cases h2
      · have := aft_len n f h; omega
    · have := aft_len n f h; omega
theorem lastTy_len : ∀ (f : Nat) {l ts a : W} {N : Nat}, l.length ≤ N → ts.length ≤ N → lastTy f l ts = some a → a.length ≤ N
  | 0, _, _, _, _, _, _, h => by simp [lastTy] at h
  | f + 1, l, ts, a, N, h1, h2, h => by
    simp only [lastTy, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨x, r, h3, h⟩ := h
    have := splitTok_len h3
    split at h
    · cases h; exact h1
    · exact lastTy_len f (by omega) (by omega) h
theorem base_len (n : W) : (base n).length ≤ n.length + 2 := by
  have h := pieces_sum n.tail
  unfold base
  rcases e : pieces n.tail with _ | ⟨p, ps⟩
  · simp
  · rw [e] at h; simp only [List.map_cons, List.sum_cons, List.length_tail] at h; simp only [List.headD_cons]; omega
theorem pn_len (n x : W) : (pn n x).length ≤ n.length + x.length + 7 := by
  have := base_len n; simp only [pn, List.length_append, List.length_cons, List.length_nil, List.length_dropLast, List.length_drop]; omega
theorem flds_len (T : W) {N : Nat} (hT : T.length ≤ N) : ∀ (f : Nat) (ts : W), ts.length ≤ N →
    (flds T f ts).1.length + (flds T f ts).2.2.length = ts.length ∧ (flds T f ts).2.1.length ≤ (5 * N + 30) * (flds T f ts).1.length
  | 0, ts, _ => by simp [flds]
  | f + 1, ts, h => by
    unfold flds
    split
    · rename_i x r e
      have l1 := name_len e; simp only [List.length_cons] at l1
      split
      · rename_i U r1 e1
        have l2 := fty_len e1
        obtain ⟨h1, h2⟩ := flds_len T hT f r1 (by omega)
        have := pn_len T x
        generalize flds T f r1 = q at h1 h2 ⊢
        obtain ⟨w, d, r2⟩ := q
        simp only [pdef, List.length_append, List.length_cons, List.length_nil, List.length_drop] at h1 h2 ⊢
        refine ⟨by omega, ?_⟩
        have : (5 * N + 30) * (x.length + (0 + 1) + U.length + w.length) = (5 * N + 30) * w.length + (5 * N + 30) * (x.length + U.length + 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        have : (5 * N + 30) * 1 ≤ (5 * N + 30) * (x.length + U.length + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      · simp
    · simp
theorem go_len (tx : W) (L : tx.length ≤ 16777216) : ∀ (f : Nat) (ts o : W), ts.length ≤ 16777216 → go tx f ts = some o → o.length ≤ 268435456 * ts.length
  | 0, _, _, _, h => by simp [go] at h
  | f + 1, ts, o, L2, h => by
    simp only [go] at h
    split at h
    · cases h; simp
    obtain ⟨⟨a, r⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    have l1 := splitTok_len h1
    dsimp only at h
    split at h
    · rename_i ha
      obtain ⟨⟨x, r1⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
      have l2 := name_len h2; dsimp only at h3; have := go_len tx L f _ _ (by simp at l2; omega) h3
      rw [ha.1] at l1; simp at l1 l2 ⊢; omega
    split at h
    · rename_i ha
      have plain : ∀ {o}, (go tx f r).map (6 :: ·) = some o → o.length ≤ 268435456 * ts.length := fun h => by
        obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
        have := go_len tx L f _ _ (by omega) h3
        rw [ha] at l1; simp at l1 ⊢; omega
      split at h
      · rename_i r1 hc
        obtain ⟨⟨x, r2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
        dsimp only at h
        split at h
        · obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have := go_len tx L f _ _ (by omega) h3
          rw [ha] at l1; simp at l1 ⊢; omega
        split at h
        · obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have := go_len tx L f _ _ (by omega) h3
          rw [ha] at l1; simp at l1 ⊢; omega
        split at h
        · obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have := go_len tx L f _ _ (by omega) h3
          rw [ha] at l1; simp at l1 ⊢; omega
        obtain ⟨T, h4, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
        have := go_len tx L f _ _ (by omega) h3
        have l2 := name_len h2
        have lc : r1.length + 1 ≤ r.length := by
          have : ∀ (f : Nat) (ts r : W) (d : Nat), close f ts d = some r → r.length ≤ ts.length := by
            intro f; induction f with
            | zero => intro ts r d h; simp [close] at h
            | succ f ih =>
              intro ts r d h; simp only [close, Option.bind_eq_some_iff, Prod.exists] at h
              obtain ⟨a, r1, h1, h⟩ := h
              have := splitTok_len h1
              split at h
              · have := ih _ _ _ h; omega
              split at h
              · split at h
                · cases h; omega
                · have := ih _ _ _ h; omega
              · have := ih _ _ _ h; omega
          simpa using this _ _ _ _ hc
        have lT : T.length ≤ 16777216 := by
          unfold guess at h4
          obtain ⟨⟨n, r3⟩, g1, g2⟩ := Option.bind_eq_some_iff.1 h4
          have ln := name_len g1
          dsimp only at g2; split at g2
          · obtain ⟨a, g3, g4⟩ := Option.bind_eq_some_iff.1 g2
            obtain ⟨r4, g5, g6⟩ := Option.bind_eq_some_iff.1 g3
            have := aft_len _ _ g5
            have := lastTy_len _ (Nat.zero_le _) (by omega : r4.length ≤ 16777216) g6
            split at g4
            · cases g4; exact this
            · cases g4
          · cases g2; omega
        have := pn_len T x
        rw [ha] at l1; simp only [List.length_append, List.length_cons, List.length_nil] at l1 ⊢; omega
      · exact plain h
    split at h
    · rename_i ha
      split at h
      · rename_i T r1 h2
        have l2 := name_len h2; simp only [List.length_cons] at l2
        obtain ⟨g1, g2⟩ := flds_len T (N := 16777216) (by omega) (r1.length + 1) r1 (by omega)
        generalize flds T (r1.length + 1) r1 = q at g1 g2 h
        obtain ⟨w, d, r2⟩ := q
        obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
        simp only at g1 g2; dsimp only at h3
        have := go_len tx L f _ _ (by omega) h3
        rw [ha] at l1; simp only [List.length_append, List.length_cons, List.length_nil] at l1 ⊢; omega
      · cases h
    · obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len tx L f _ _ (by omega) h3
      simp only [List.length_append]; omega

/-- **the stage meets its specification** -/
theorem t273_sound (t : Buf) (L : t.length < 16777216) (h : t273 t ≠ []) : prj t = some (t273 t) ∧ (t273 t).length < 16777216 := by
  unfold t273 at h ⊢; simp only at h ⊢
  have N := t272_ok L 16777216 (t.length + 1) 0 (by simp) (by simpa using L) (by simp)
  simp only [UInt64.toNat_zero, List.drop_zero] at N
  unfold prj
  by_cases h1 : t272 16777216 t 0 = 1
  · rw [ite_eq_left (bt h1), ite_eq_left (N.1 h1)]; exact ⟨rfl, L⟩
  rw [ite_eq_right (bn h1)] at h ⊢
  rw [ite_eq_right (fun e => h1 (N.2 e))]
  by_cases hs : bsize (t169 16777216 t 0 bnew) < 16777216
  · rw [ite_eq_left hs] at h ⊢
    obtain ⟨r, g1, g2⟩ := t169_ok L 16777216 (t.length + 1) 0 bnew (by simp) (by simpa using L) (by simp) h
    simp only [UInt64.toNat_zero, List.drop_zero] at g1
    have g2 : t169 16777216 t 0 bnew = r := by simpa [bnew] using g2
    have hl : r.length < 16777216 := by
      have := go_len t (by omega) _ _ _ (by omega) g1; rw [g2] at hs
      rw [UInt64.lt_iff_toNat_lt] at hs; simp [bsize] at hs; omega
    rw [g2]; exact ⟨by rw [g1, Option.bind_some, ite_eq_left (by simpa using hl)], hl⟩
  · rw [ite_eq_right hs] at h; exact absurd rfl h

theorem noPrj_plain : ∀ (f : Nat) (ts : W), plain f ts = true → noPrj f ts = true
  | 0, _, h => by cases h
  | f + 1, ts, h => by
    cases ts with
    | nil => rfl
    | cons k l =>
      cases hs : splitTok (k :: l) with
      | none => cases plain_none h hs
      | some q =>
        obtain ⟨a, r⟩ := q
        obtain ⟨-, -, h3, -, -, -⟩ := plain_cons h hs
        have : (r.head? == some 55) = false := beq_eq_false_iff_ne.2 (plain_hd h3 (.inl rfl))
        simp only [noPrj, hs, this, Bool.and_false, Bool.not_false, Bool.true_and]; exact noPrj_plain f r h3

/-- **both stages, with the scan before them** -/
theorem t352_sound (t : Buf) (L : t.length < 16777216) (hB : By t) (h : t352 t ≠ []) : (dots t).bind prj = some (t352 t) ∧ (t352 t).length < 16777216 := by
  unfold t352 at h ⊢
  split at h
  · rename_i e; rw [ite_eq_left e]
    have P := t351_ok L hB 16777216 (t.length + 1) 0 (by simp) (by simp) (beq_iff_eq.1 e)
    simp only [UInt64.toNat_zero, List.drop_zero] at P
    rw [dots_id P L, Option.bind_some]; unfold prj; rw [ite_eq_left (noPrj_plain _ _ P)]; exact ⟨rfl, L⟩
  · rename_i e; rw [ite_eq_right e]
    have hd := t162_sound t L hB (by intro e; rw [e] at h; exact h (by decide))
    rw [hd.1, Option.bind_some]; exact t273_sound _ hd.2 h

end PrjSpec
