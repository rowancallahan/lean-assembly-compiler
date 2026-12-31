/- Nano/Lexer/DotSound: the code of the stage for dotted names and brackets (`C.t160` to `C.t162`) meets `DotSpec.dots`. -/
import Nano.Lexer.CmpSound
import Nano.Lexer.FunSound
import Nano.Lexer.DotSpec
namespace DotSpec
open C DsSpec

theorem bt {a b : UInt64} (h : a = b) : (a == b) = true := by simpa using h
theorem bn {a b : UInt64} (h : a ≠ b) : ¬ (a == b) = true := by simpa using h

theorem headDrop {t : Buf} {e : UInt64} {k : UInt64} (hk : k ≠ 0) : ((t.drop e.toNat).head? = some k) ↔ (bget t e = k) := by
  rw [BufL.bget_eq_getD, List.head?_drop, List.getD_eq_getElem?_getD]
  cases h : t[e.toNat]? with
  | none => simp; exact fun e => hk e.symm
  | some v => simp

theorem pos_lt {t : Buf} {e : UInt64} (h : bget t e ≠ 0) : e.toNat < t.length := by
  apply Classical.byContradiction; intro hn; apply h
  rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem w55 : (55 : UInt64) ≠ 0 := by decide
theorem w14 : (14 : UInt64) ≠ 0 := by decide

/-- the token at `i` -/
theorem tok0 {t : Buf} (L : t.length < 16777216) {i : UInt64} (hi : i.toNat < t.length) :
    (t0 t i = 0 ∧ splitTok (t.drop i.toNat) = none) ∨ (t0 t i ≠ 0 ∧ i.toNat < (t0 t i).toNat ∧ (t0 t i).toNat ≤ t.length ∧
      splitTok (t.drop i.toNat) = some (slice t i.toNat (t0 t i).toNat, t.drop (t0 t i).toNat) ∧
      (slice t i.toNat (t0 t i).toNat).head? = some (bget t i)) := by
  by_cases h0 : t0 t i = 0
  · exact .inl ⟨h0, t0_none t i L hi h0⟩
  · obtain ⟨a1, a2, a3⟩ := t0_sound t i L hi h0
    refine .inr ⟨h0, a1, a2, a3, ?_⟩
    rw [slice_head t _ _ a1 a2, BufL.bget_eq_getD]

/-- the test for `with` at `e` -/
theorem with_at {t : Buf} (L : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) (h : t3 t e (t0 t e) = 1) :
    e.toNat < (t0 t e).toNat ∧ (t0 t e).toNat ≤ t.length ∧ splitTok (t.drop e.toNat) = some (WITH, t.drop (t0 t e).toNat) := by
  have hi : e.toNat < t.length := by
    apply Classical.byContradiction; intro hn
    have b0 : bget t e = 0 := by
      apply Classical.byContradiction; intro hb; exact hn (pos_lt hb)
    simp only [t3, b0] at h; rw [ite_eq_right (show ¬ ((0 : UInt64) == 14) = true by decide), ite_self] at h; exact absurd h (by decide)
  rcases tok0 L hi with ⟨h0, -⟩ | ⟨-, a1, a2, a3, -⟩
  · have : ¬ (t0 t e == e + 10) = true := by
      rw [h0]; simp; intro hh; have := congrArg UInt64.toNat hh; rw [UInt64.toNat_add] at this; simp at this; omega
    unfold t3 at h; rw [ite_eq_right this] at h; exact absurd h (by decide)
  · rw [t3_eq t e _ L a1 a2] at h
    split at h
    · rename_i hw; rw [hw] at a3; exact ⟨a1, a2, a3⟩
    · exact absurd h (by decide)

theorem t160_sound {t : Buf} (L : t.length < 16777216) : ∀ (n f : Nat) (i : UInt64), i.toNat ≤ t.length → t.length - i.toNat < f →
    t.length - i.toNat < n → ((t160 n t i = 1) ↔ (isWith f (t.drop i.toNat) = true))
  | 0, _, _, _, _, h => by omega
  | _ + 1, 0, _, _, h, _ => by omega
  | n + 1, f + 1, i, hi, h1, h2 => by
    simp only [t160, isWith]
    by_cases h14 : bget t i = 14
    · have hl := pos_lt (by rw [h14]; exact w14)
      rw [ite_eq_left (bt h14)]
      rcases tok0 L hl with ⟨h0, a⟩ | ⟨h0, a1, a2, a3, a4⟩
      · rw [ite_eq_left (bt h0), a]; simp
      rw [ite_eq_right (bn h0), a3]; simp only [a4, h14, headDrop w55, beq_self_eq_true, Bool.true_and]
      generalize t0 t i = e at *
      by_cases h55 : bget t e = 55
      · have hel := pos_lt (by rw [h55]; exact w55)
        have e1 : (e + 1).toNat = e.toNat + 1 := add1 (by omega)
        rw [ite_eq_left (bt h55), ite_eq_left h55, List.tail_drop, ← e1]
        exact t160_sound L n f (e + 1) (by omega) (by omega) (by omega)
      · rw [ite_eq_right (bn h55), ite_eq_right h55]
        constructor
        · intro h; rw [(with_at L a2 h).2.2]; simp
        · intro h
          by_cases hel : e.toNat < t.length
          · rcases tok0 L hel with ⟨-, b⟩ | ⟨-, b1, b2, b3, -⟩
            · rw [b] at h; simp at h
            · rw [b3] at h; rw [t3_eq t e _ L b1 b2]; simp at h; rw [ite_eq_left h]
          · rw [List.drop_eq_nil_of_le (by omega)] at h; simp [splitTok] at h
    · rw [ite_eq_right (bn h14)]
      constructor
      · intro h; exact absurd h (by decide)
      · intro h
        by_cases hl : i.toNat < t.length
        · rcases tok0 L hl with ⟨-, b⟩ | ⟨-, -, -, b3, b4⟩
          · rw [b] at h; simp at h
          · rw [b3] at h; simp [b4, h14] at h
        · rw [List.drop_eq_nil_of_le (by omega)] at h; simp [splitTok] at h

theorem t3_01 (t : Buf) (i e : UInt64) : t3 t i e = 0 ∨ t3 t i e = 1 := by
  unfold t3; repeat' split
  all_goals simp
theorem t160_01 (t : Buf) : ∀ (n : Nat) (i : UInt64), t160 n t i = 0 ∨ t160 n t i = 1
  | 0, _ => .inl rfl
  | n + 1, i => by
    simp only [t160]; repeat' split
    all_goals first | exact .inl rfl | exact t160_01 t n _ | exact t3_01 _ _ _
theorem t160_eq {t : Buf} (L : t.length < 16777216) (f : Nat) (i : UInt64) (hi : i.toNat ≤ t.length) (h : t.length - i.toNat < f) :
    t160 16777216 t i = if isWith f (t.drop i.toNat) then 1 else 0 := by
  have s := t160_sound L 16777216 f i hi h (by omega)
  rcases t160_01 t 16777216 i with e | e
  · rw [e] at s ⊢; rw [ite_eq_right (fun h => absurd (s.2 h) (by decide))]
  · rw [ite_eq_left (s.1 e), e]

theorem q_and (c w : Bool) : ((if c then (1 : UInt64) else 0) + (if w then 2 else 0)) &&& 1 = if c then 1 else 0 := by
  cases c <;> cases w <;> decide
theorem q_or (c w : Bool) : ((if c then (1 : UInt64) else 0) + (if w then 2 else 0)) ||| 1 =
    (if true then (1 : UInt64) else 0) + (if w then 2 else 0) := by
  cases c <;> cases w <;> decide
theorem q_lt (c w : Bool) : ((if c then (1 : UInt64) else 0) + (if w then 2 else 0) < 2) ↔ w = false := by
  cases c <;> cases w <;> decide
theorem q_0 (c w : Bool) : (((if c then (1 : UInt64) else 0) + (if w then 2 else 0)) == 0) = !(c || w) := by
  cases c <;> cases w <;> decide

theorem slice_tail {t : Buf} {i e : Nat} (h : i < e) (he : e ≤ t.length) : slice t (i + 1) e = (slice t i e).tail := by
  unfold slice
  rw [drop_cons' (show i < t.length by omega), show e - i = (e - (i + 1)) + 1 by omega]; rfl
theorem slice_init {t : Buf} {i e : Nat} (h : i < e) (he : e ≤ t.length) : slice t i (e - 1) = (slice t i e).dropLast := by
  unfold slice
  rw [List.dropLast_take (by simp; omega)]; congr 1; omega

/-- a token that starts with 14 has another word -/
theorem id_len {t : Buf} (L : t.length < 16777216) {i : UInt64} (hi : i.toNat < t.length) (h14 : bget t i = 14)
    (h0 : t0 t i ≠ 0) : i.toNat + 2 ≤ (t0 t i).toNat := by
  obtain ⟨a1, a2, a3⟩ := t0_sound t i L hi h0
  rw [drop_cons' hi, ← BufL.bget_eq_getD, h14] at a3
  simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at a3
  obtain ⟨m, r, b1, b2, -⟩ := a3
  have hm : m ≠ [] := by
    intro e; subst e; unfold identTok at b1; split at b1
    · simp at b1
    · simp at b1
    · cases b1
  have := congrArg List.length b2
  rw [slice_len (by omega) a2] at this
  cases m with
  | nil => exact absurd rfl hm
  | cons _ _ => simp at this; omega

theorem w18 : (18 : UInt64) ≠ 0 := by decide

/-! ### `Option`, `none`, `some` (t360, t361) -/
/-- a name's characters -/
theorem id_chars : ∀ (n : Nat) (l m r : List UInt64), l.length ≤ n → identTok l = some (m, r) → ∃ cs : List UInt64, m = cs.flatMap (fun c => [1, c]) ++ [0]
  | 0, l, m, r, hl, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [identTok] at h
  | n + 1, l, m, r, hl, h => by
    unfold identTok at h; split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact ⟨[], h.1.symm⟩
    · rename_i b r1
      obtain ⟨⟨w', r'⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      simp only [List.length_cons] at hl
      obtain ⟨cs, rfl⟩ := id_chars n _ _ _ (by omega) h1
      exact ⟨b :: cs, by simp⟩
    · cases h
theorem t258_cs {t : Buf} (L : t.length < 16777216) : ∀ (n : Nat) (cs r : List UInt64) (i a : UInt64), i.toNat ≤ t.length → t.drop i.toNat = cs.flatMap (fun c => [1, c]) ++ 0 :: r →
    t258 n t i a = (cs.take n).foldl (fun a c => a * 256 + c) a
  | 0, _, _, _, _, _, _ => by simp [t258]
  | n + 1, [], r, i, a, hi, h => by
    have : bget t i = 0 := by rw [BufL.bget_eq_getD]; have := congrArg (·.getD 0 0) h; simpa [List.getD_eq_getElem?_getD] using this
    simp [t258, this]
  | n + 1, c :: cs, r, i, a, hi, h => by
    have g0 : bget t i = 1 := by rw [BufL.bget_eq_getD]; have := congrArg (·.getD 0 0) h; simpa [List.getD_eq_getElem?_getD] using this
    have hl := pos_lt (by rw [g0]; decide)
    have i1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
    have g1 : bget t (i + 1) = c := by rw [BufL.bget_eq_getD, i1]; have := congrArg (·.getD 1 0) h; simpa [List.getD_eq_getElem?_getD] using this
    have i2 : (i + 2).toNat = i.toNat + 2 := add2 (by omega)
    have hd : t.drop (i + 2).toNat = cs.flatMap (fun c => [1, c]) ++ 0 :: r := by rw [i2, ← List.drop_drop, h]; rfl
    have hl2 : (i + 2).toNat ≤ t.length := by
      have := congrArg List.length h; simp at this; omega
    simp only [t258, g0, g1, beq_self_eq_true, ite_true, List.take_succ_cons, List.foldl_cons]
    exact t258_cs L n cs r (i + 2) _ hl2 hd
theorem fm_len : ∀ cs : List UInt64, (cs.flatMap (fun c => [1, c])).length = 2 * cs.length
  | [] => rfl
  | c :: cs => by rw [List.flatMap_cons, List.length_append, fm_len cs]; simp; omega
/-- the characters of the name at `i` -/
theorem name_chars {t : Buf} (L : t.length < 16777216) {i : UInt64} (hl : i.toNat < t.length) (h14 : bget t i = 14) (h0 : t0 t i ≠ 0) :
    ∃ (cs r : List UInt64), slice t i.toNat (t0 t i).toNat = 14 :: (cs.flatMap (fun c => [1, c]) ++ [0]) ∧ t.drop (i + 1).toNat = cs.flatMap (fun c => [1, c]) ++ 0 :: r ∧
      (t0 t i).toNat = i.toNat + 2 * cs.length + 2 ∧ ∀ c ∈ cs, c ∈ t := by
  obtain ⟨a1, a2, a3⟩ := t0_sound t i L hl h0
  have i1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
  have ln := slice_len (t := t) (Nat.le_of_lt a1) a2
  rw [drop_cons' hl, ← BufL.bget_eq_getD, h14] at a3
  simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at a3
  obtain ⟨m, r, b1, b2, -⟩ := a3
  obtain ⟨cs, rfl⟩ := id_chars _ _ _ _ (Nat.le_refl _) b1
  have hap := identTok_app _ _ (Nat.le_refl _) b1
  have hf := fm_len cs
  refine ⟨cs, r, b2.symm, by rw [i1, hap]; simp, ?_, fun c hc => ?_⟩
  · rw [← b2, List.length_cons, List.length_append, hf] at ln; simp at ln; omega
  · have : c ∈ t.drop (i.toNat + 1) := by rw [hap]; simp; exact .inl ⟨c, hc, by simp⟩
    exact List.mem_of_mem_drop this

theorem f4 (cs : List UInt64) (hB : ∀ c ∈ cs, c.toNat < 256) (h : cs.length = 4) : ((cs.take 4).foldl (fun a c => a * 256 + c) 0 = 1852796517 ↔ cs = [110, 111, 110, 101]) ∧
    ((cs.take 4).foldl (fun a c => a * 256 + c) 0 = 1936682341 ↔ cs = [115, 111, 109, 101]) := by
  match cs, h with
  | [a, b, c, d], _ =>
    have ha := hB a (by simp); have hb := hB b (by simp); have hc := hB c (by simp); have hd := hB d (by simp)
    have q1 : ((0 : UInt64) * 256 + a).toNat = 0 * 256 + a.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul]; simp
    have q2 : (((0 : UInt64) * 256 + a) * 256 + b).toNat = (0 * 256 + a.toNat) * 256 + b.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul, q1]; simp; omega
    have q3 : ((((0 : UInt64) * 256 + a) * 256 + b) * 256 + c).toNat = ((0 * 256 + a.toNat) * 256 + b.toNat) * 256 + c.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul, q2]; simp; omega
    have q4 : (((((0 : UInt64) * 256 + a) * 256 + b) * 256 + c) * 256 + d).toNat = (((0 * 256 + a.toNat) * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul, q3]; simp; omega
    simp only [List.take, List.foldl, List.cons.injEq, and_true, ← UInt64.toNat_inj, q4, UInt64.reduceToNat]
    constructor <;> (constructor <;> intro h <;> omega)

theorem f6 (cs : List UInt64) (hB : ∀ c ∈ cs, c.toNat < 256) (h : cs.length = 6) : ((cs.take 6).foldl (fun a c => a * 256 + c) 0 = 87344407998318 ↔ cs = [79, 112, 116, 105, 111, 110]) := by
  match cs, h with
  | [a, b, c, d, e, f], _ =>
    have ha := hB a (by simp); have hb := hB b (by simp); have hc := hB c (by simp); have hd := hB d (by simp); have he := hB e (by simp); have hf := hB f (by simp)
    have q1 : ((0 : UInt64) * 256 + a).toNat = 0 * 256 + a.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul]; simp
    have q2 : (((0 : UInt64) * 256 + a) * 256 + b).toNat = (0 * 256 + a.toNat) * 256 + b.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul, q1]; simp; omega
    have q3 : ((((0 : UInt64) * 256 + a) * 256 + b) * 256 + c).toNat = ((0 * 256 + a.toNat) * 256 + b.toNat) * 256 + c.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul, q2]; simp; omega
    have q4 : (((((0 : UInt64) * 256 + a) * 256 + b) * 256 + c) * 256 + d).toNat = (((0 * 256 + a.toNat) * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul, q3]; simp; omega
    have q5 : ((((((0 : UInt64) * 256 + a) * 256 + b) * 256 + c) * 256 + d) * 256 + e).toNat = ((((0 * 256 + a.toNat) * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat) * 256 + e.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul, q4]; simp; omega
    have q6 : (((((((0 : UInt64) * 256 + a) * 256 + b) * 256 + c) * 256 + d) * 256 + e) * 256 + f).toNat = (((((0 * 256 + a.toNat) * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat) * 256 + e.toNat) * 256 + f.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul, q5]; simp; omega
    simp only [List.take, List.foldl, List.cons.injEq, and_true, ← UInt64.toNat_inj, q6, UInt64.reduceToNat]
    constructor <;> intro h <;> omega

/-- all words are bytes -/
abbrev By (t : List UInt64) : Prop := ∀ w ∈ t, w.toNat < 256
/-- `t360`: which of the three names -/
theorem t360_eq {t : Buf} (L : t.length < 16777216) (hB : By t) {i : UInt64} (hl : i.toNat < t.length) (h14 : bget t i = 14) (h0 : t0 t i ≠ 0) :
    t360 t i (t0 t i) = if slice t i.toNat (t0 t i).toNat = OPTW then 1 else if slice t i.toNat (t0 t i).toNat = NONEW then 2 else if slice t i.toNat (t0 t i).toNat = SOMEW then 3 else 0 := by
  obtain ⟨cs, r, a1, a2, a3, a4⟩ := name_chars L hl h14 h0
  have hB' : ∀ c ∈ cs, c.toNat < 256 := fun c hc => hB c (a4 c hc)
  have i1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
  have inj : ∀ x : List UInt64, (14 :: (cs.flatMap (fun c => [1, c]) ++ [0]) : List UInt64) = 14 :: (x.flatMap (fun c => [1, c]) ++ [0]) ↔ cs = x := by
    intro x; simp only [List.cons.injEq, true_and, List.append_cancel_right_eq]
    clear a1 a2 a3 a4 hB'
    constructor
    · intro h; induction cs generalizing x with
      | nil => cases x with
        | nil => rfl
        | cons _ _ => simp at h
      | cons c cs ih => cases x with
        | nil => simp at h
        | cons y x => simp at h; rw [h.1, ih x h.2]
    · rintro rfl; rfl
  have e1 : OPTW = 14 :: (([79, 112, 116, 105, 111, 110] : List UInt64).flatMap (fun c => [1, c]) ++ [0]) := rfl
  have e2 : NONEW = 14 :: (([110, 111, 110, 101] : List UInt64).flatMap (fun c => [1, c]) ++ [0]) := rfl
  have e3 : SOMEW = 14 :: (([115, 111, 109, 101] : List UInt64).flatMap (fun c => [1, c]) ++ [0]) := rfl
  rw [a1, e1, e2, e3]; simp only [inj]
  have t1 : (t0 t i == i + 10) = decide (cs.length = 4) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, add10 (by omega), a3]; omega
  have t2 : (t0 t i == i + 14) = decide (cs.length = 6) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, addU (by omega) (by decide), a3]; simp; omega
  unfold t360; simp only [t1, t2, t258_cs L _ cs r (i + 1) 0 (by omega) a2, beq_iff_eq, decide_eq_true_eq]
  by_cases h4 : cs.length = 4
  · obtain ⟨u1, u2⟩ := f4 cs hB' h4
    have n6 : cs ≠ [79, 112, 116, 105, 111, 110] := by rintro rfl; simp at h4
    simp only [h4, ite_true, u1, u2, n6, ite_false]
  · have n1 : cs ≠ [110, 111, 110, 101] := by rintro rfl; simp at h4
    have n2 : cs ≠ [115, 111, 109, 101] := by rintro rfl; simp at h4
    simp only [h4, n1, n2, ite_false]
    by_cases h6 : cs.length = 6
    · simp only [h6, ite_true, f6 cs hB' h6]
    · have n6 : cs ≠ [79, 112, 116, 105, 111, 110] := by rintro rfl; simp at h6
      simp only [h6, n6, ite_false]
theorem t360_0 (t : Buf) {i : UInt64} (hi : i.toNat < 16777216) : t360 t i 0 = 0 := by
  have a : ¬ ((0 : UInt64) == i + 10) = true := by
    intro e; have := congrArg UInt64.toNat (beq_iff_eq.1 e); rw [add10 hi] at this; simp at this
  have b : ¬ ((0 : UInt64) == i + 14) = true := by
    intro e; have := congrArg UInt64.toNat (beq_iff_eq.1 e); rw [addU hi (by decide)] at this; simp at this
  unfold t360; rw [ite_eq_right a, ite_eq_right b]
theorem pkO (o : Buf) : t260 7 828705143814095374 o = o ++ [14, 1, 37, 1, 111, 1, 46] := by simp [t260, bpush]; decide
theorem pkN (o : Buf) : t260 5 7628005835278 o = o ++ [14, 1, 37, 1, 111] := by simp [t260, bpush]; decide
/-- `t361` is `opt` -/
theorem t361_eq {t : Buf} (L : t.length < 16777216) (hB : By t) {i : UInt64} (hl : i.toNat < t.length) (h14 : bget t i = 14) (h0 : t0 t i ≠ 0) (o : Buf) :
    t361 t i (t0 t i) o = o ++ opt (slice t i.toNat (t0 t i).toNat) := by
  obtain ⟨a1, a2, a3⟩ := t0_sound t i L hl h0
  have i1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
  have hs := slice_tail a1 a2
  unfold t361 opt; simp only [t360_eq L hB hl h14 h0]
  rw [t6_eq _ t _ _ _ L a2 (by omega) (by omega), t6_eq _ t _ _ _ L a2 (by omega) (by omega), i1, hs]
  generalize slice t i.toNat (t0 t i).toNat = A
  by_cases x1 : A = OPTW
  · simp [x1, bpush]
  by_cases x2 : A = NONEW
  · subst x2; rw [pkO]; simp [ON, show NONEW ≠ OPTW by decide]
  by_cases x3 : A = SOMEW
  · subst x3; rw [pkO]; simp [ON, show SOMEW ≠ OPTW by decide, show SOMEW ≠ NONEW by decide]
  simp [x1, x2, x3]

/-! ### the fields of a constructor (t362 to t365) -/
/-- a token of one word -/
theorem tok1 {t : Buf} (L : t.length < 16777216) {i k : UInt64} (h : bget t i = k) (h5 : k ≠ 5) (h14 : k ≠ 14) (h0 : k ≠ 0) :
    i.toNat < t.length ∧ t0 t i = i + 1 ∧ (i + 1).toNat = i.toNat + 1 ∧ splitTok (t.drop i.toNat) = some ([k], t.drop (i + 1).toNat) := by
  have hl := pos_lt (by rw [h]; exact h0)
  have i1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
  refine ⟨hl, by simp [t0, h, h5, h14], i1, ?_⟩
  rw [drop_cons' hl, ← BufL.bget_eq_getD, h, i1]; simp [splitTok, h5, h14]
/-- one word or name -/
theorem t362_ok {t : Buf} (L : t.length < 16777216) (hB : By t) (i : UInt64) (o : Buf) (h : (t362 t i o).1 ≠ 0) :
    ∃ w a, splitTok (t.drop i.toNat) = some (a, t.drop (t362 t i o).1.toNat) ∧ (if a = [3] ∨ a = [38] ∨ (a.head? = some 14 ∧ a ≠ OPTW) then some (a, t.drop (t362 t i o).1.toNat) else if a = [113] then some (bool 113, t.drop (t362 t i o).1.toNat) else none) =
      some (w, t.drop (t362 t i o).1.toNat) ∧ (t362 t i o).2 = o ++ w ∧ i.toNat < (t362 t i o).1.toNat ∧ (t362 t i o).1.toNat ≤ t.length := by
  unfold t362 at h ⊢; simp only at h ⊢
  by_cases k14 : bget t i = 14
  · rw [ite_eq_left (bt k14)] at h ⊢
    have hl := pos_lt (by rw [k14]; exact w14)
    rcases tok0 L hl with ⟨h0, -⟩ | ⟨h0, a1, a2, a3, a4⟩
    · rw [h0] at h; exact absurd rfl h
    simp only [beq_iff_eq, h0, ite_false, t360_eq L hB hl k14 h0] at h ⊢
    have n : slice t i.toNat (t0 t i).toNat ≠ OPTW := by intro e; rw [ite_eq_left e] at h; exact h rfl
    have n' : ¬ (if slice t i.toNat (t0 t i).toNat = OPTW then (1 : UInt64) else if slice t i.toNat (t0 t i).toNat = NONEW then 2 else if slice t i.toNat (t0 t i).toNat = SOMEW then 3 else 0) = 1 := by
      rw [ite_eq_right n]; split
      · decide
      · split <;> decide
    rw [ite_eq_right n']
    exact ⟨_, _, a3, by rw [ite_eq_left (.inr (.inr ⟨by rw [a4, k14], n⟩))], t6_eq _ t _ _ _ L a2 (by omega) (by omega), a1, a2⟩
  rw [ite_eq_right (bn k14)] at h ⊢
  by_cases k3 : bget t i = 3
  · obtain ⟨b1, b2, b3, b4⟩ := tok1 L k3 (by decide) (by decide) (by decide)
    rw [ite_eq_left (bt k3), b2]
    exact ⟨_, _, b4, by rw [ite_eq_left (.inl rfl)], by simp [bpush], by simp only; omega, by simp only; omega⟩
  rw [ite_eq_right (bn k3)] at h ⊢
  by_cases k38 : bget t i = 38
  · obtain ⟨b1, b2, b3, b4⟩ := tok1 L k38 (by decide) (by decide) (by decide)
    rw [ite_eq_left (bt k38), b2]
    exact ⟨_, _, b4, by rw [ite_eq_left (.inr (.inl rfl))], by simp [bpush], by simp only; omega, by simp only; omega⟩
  rw [ite_eq_right (bn k38)] at h ⊢
  by_cases k113 : bget t i = 113
  · obtain ⟨b1, b2, b3, b4⟩ := tok1 L k113 (by decide) (by decide) (by decide)
    rw [ite_eq_left (bt k113), b2]
    exact ⟨_, _, b4, by rw [ite_eq_right (by decide), ite_eq_left rfl], by simp [t330, bool, bpush], by simp only; omega, by simp only; omega⟩
  · rw [ite_eq_right (bn k113)] at h; exact absurd rfl h
/-- a field's type -/
theorem t363_ok {t : Buf} (L : t.length < 16777216) (hB : By t) (i : UInt64) (o : Buf) (hi : i.toNat ≤ t.length) (h : (t363 t i o).1 ≠ 0) :
    ∃ w, cty (t.drop i.toNat) = some (w, t.drop (t363 t i o).1.toNat) ∧ (t363 t i o).2 = o ++ w ∧ i.toNat < (t363 t i o).1.toNat ∧ (t363 t i o).1.toNat ≤ t.length := by
  unfold t363 at h ⊢
  have hO : ((if (bget t i == 14) = true then t360 t i (t0 t i) else 0) == 1) = true ↔ ∃ r, splitTok (t.drop i.toNat) = some (OPTW, r) := by
    by_cases k14 : bget t i = 14
    · have hl := pos_lt (by rw [k14]; exact w14)
      rw [ite_eq_left (bt k14)]
      rcases tok0 L hl with ⟨h0, a⟩ | ⟨h0, a1, a2, a3, a4⟩
      · rw [h0, t360_0 t (by omega), a]; simp
      · rw [t360_eq L hB hl k14 h0, a3]
        by_cases x : slice t i.toNat (t0 t i).toNat = OPTW
        · simp [x]
        · rw [ite_eq_right x]; simp only [Option.some.injEq, Prod.mk.injEq, x, false_and, exists_false, iff_false]
          split
          · decide
          · split <;> decide
    · rw [ite_eq_right (bn k14)]
      refine ⟨fun e => absurd e (by decide), fun ⟨r, e⟩ => ?_⟩
      have := splitTok_head e; exact absurd ((headDrop w14).1 this.symm) k14
  by_cases c : ((if (bget t i == 14) = true then t360 t i (t0 t i) else 0) == 1) = true
  · rw [ite_eq_left c] at h ⊢
    obtain ⟨r, hr⟩ := hO.1 c
    have k14 : bget t i = 14 := (headDrop w14).1 (splitTok_head hr).symm
    have hl := pos_lt (by rw [k14]; exact w14)
    rcases tok0 L hl with ⟨h0, a⟩ | ⟨h0, a1, a2, a3, a4⟩
    · rw [a] at hr; cases hr
    obtain ⟨w, a, b1, b2, b3, b4, b5⟩ := t362_ok L hB _ _ h
    rw [a3] at hr; have hr := (Prod.mk.inj (Option.some.inj hr)).1
    refine ⟨121 :: w, ?_, by rw [b3]; simp [bpush], by omega, b5⟩
    unfold cty; simp only [a3, hr, ite_true, b1, Option.bind_some, b2, Option.map_some]
  · rw [ite_eq_right c] at h ⊢
    obtain ⟨w, a, b1, b2, b3, b4, b5⟩ := t362_ok L hB _ _ h
    refine ⟨w, ?_, b3, b4, b5⟩
    have n : a ≠ OPTW := by rintro rfl; exact c (hO.2 ⟨_, b1⟩)
    unfold cty; simp only [b1, n, ite_false, Option.bind_some]; exact b2

/-- the names of a group -/
theorem t364_ok {t : Buf} (L : t.length < 16777216) {s e : UInt64} (hs : s.toNat < e.toNat) (he : e.toNat ≤ t.length) : ∀ (n f : Nat) (k i : UInt64) (o : Buf), i.toNat ≤ t.length →
    t.length - i.toNat < f → k.toNat ≤ 10 → (t364 n t s e k i o).1 ≠ 0 →
    ∃ w, cnms (slice t s.toNat e.toNat) f k.toNat (t.drop i.toNat) = some ((t364 n t s e k i o).2.1.toNat, w, t.drop (t364 n t s e k i o).1.toNat) ∧ (t364 n t s e k i o).2.2 = o ++ w ∧
      i.toNat < (t364 n t s e k i o).1.toNat ∧ (t364 n t s e k i o).1.toNat ≤ t.length ∧ k.toNat ≤ (t364 n t s e k i o).2.1.toNat ∧ (t364 n t s e k i o).2.1.toNat ≤ 10
  | 0, _, _, _, _, _, _, _, h => by simp [t364] at h
  | _ + 1, 0, _, _, _, _, h, _, _ => by omega
  | n + 1, f + 1, k, i, o, hi, h1, hk, h => by
    simp only [t364] at h ⊢
    by_cases k8 : bget t i = 8
    · obtain ⟨b1, b2, b3, b4⟩ := tok1 L k8 (by decide) (by decide) (by decide)
      rw [ite_eq_left (bt k8)]
      exact ⟨[8], by simp [cnms, b4], by simp [bpush], by simp only; omega, by simp only; omega, Nat.le_refl _, hk⟩
    rw [ite_eq_right (bn k8)] at h ⊢
    by_cases c : ((if (bget t i == 14) = true then if (t0 t i == 0) = true then (0 : UInt64) else if k < 10 then 1 - t4 t i (t0 t i) else 0 else 0) == 1) = true
    case neg => rw [ite_eq_right c] at h; exact absurd rfl h
    rw [ite_eq_left c] at h ⊢
    have k14 : bget t i = 14 := by
      apply Classical.byContradiction; intro x; rw [ite_eq_right (bn x)] at c; exact absurd c (by decide)
    rw [ite_eq_left (bt k14)] at c
    have h0 : t0 t i ≠ 0 := by intro x; rw [ite_eq_left (bt x)] at c; exact absurd c (by decide)
    rw [ite_eq_right (bn h0)] at c
    have k9 : k < 10 := by apply Classical.byContradiction; intro x; rw [ite_eq_right x] at c; exact absurd c (by decide)
    rw [ite_eq_left k9] at c
    have hl := pos_lt (by rw [k14]; exact w14)
    rcases tok0 L hl with ⟨h0', -⟩ | ⟨-, a1, a2, a3, a4⟩
    · exact absurd h0' h0
    have nw : slice t i.toNat (t0 t i).toNat ≠ WILD := by
      intro x; rw [t4_eq t i _ L a1 a2, ite_eq_left x] at c; exact absurd c (by decide)
    have k9' : k.toNat < 10 := by simpa using UInt64.lt_iff_toNat_lt.1 k9
    have k1 : (k + 1).toNat = k.toNat + 1 := add1 (by omega)
    have em : (e - 1).toNat = e.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
    obtain ⟨w, g1, g2, g3, g4, g5, g6⟩ := t364_ok L hs he n f (k + 1) (t0 t i) _ a2 (by omega) (by omega) h
    rw [k1] at g1 g5
    refine ⟨slice t i.toNat (t0 t i).toNat ++ fldN (slice t s.toNat e.toNat) k.toNat ++ w, ?_, ?_, by omega, g4, by omega, g6⟩
    · simp only [cnms, a3, Option.bind_some]
      rw [ite_eq_right (by intro x; rw [x] at a4; simp at a4; rw [k14] at a4; exact absurd a4 (by decide)), ite_eq_left ⟨by rw [a4, k14], nw, by omega⟩, g1]; rfl
    · rw [g2, t6_eq _ t _ _ _ L (by omega) (by omega) (by omega), t6_eq _ t _ _ _ L a2 (by omega) (by omega), em, slice_init hs he]
      have hk' : UInt64.ofNat k.toNat = k := by simp
      simp [fldN, bpush, hk']

/-- the groups of a constructor -/
theorem t365_ok {t : Buf} (L : t.length < 16777216) (hB : By t) {s e : UInt64} (hs : s.toNat < e.toNat) (he : e.toNat ≤ t.length) : ∀ (n f : Nat) (k i : UInt64) (o : Buf), i.toNat ≤ t.length →
    t.length - i.toNat < f → k.toNat ≤ 10 → (t365 n t s e k i o).1 ≠ 0 →
    ∃ w, cgrp (slice t s.toNat e.toNat) f k.toNat (t.drop i.toNat) = some (w, t.drop (t365 n t s e k i o).1.toNat) ∧ (t365 n t s e k i o).2 = o ++ w ∧
      i.toNat ≤ (t365 n t s e k i o).1.toNat ∧ (t365 n t s e k i o).1.toNat ≤ t.length
  | 0, _, _, _, _, _, _, _, h => by simp [t365] at h
  | _ + 1, 0, _, _, _, _, h, _, _ => by omega
  | n + 1, f + 1, k, i, o, hi, h1, hk, h => by
    simp only [t365] at h ⊢
    by_cases k6 : bget t i = 6
    · obtain ⟨b1, b2, b3, b4⟩ := tok1 L k6 (by decide) (by decide) (by decide)
      have hd : t.drop i.toNat = 6 :: t.drop (i + 1).toNat := by rw [drop_cons' b1, ← BufL.bget_eq_getD, k6, b3]
      rw [ite_eq_left (bt k6)] at h ⊢
      have A := t364_ok L hs he 16777216 (f + 1) k (i + 1) (t26 o 6) (by omega) (by omega) hk
      generalize t364 16777216 t s e k (i + 1) (t26 o 6) = R at A h ⊢
      obtain ⟨j, q, o1⟩ := R
      simp only at A h ⊢
      have C := t363_ok L hB j o1
      generalize t363 t j o1 = R at C h ⊢
      obtain ⟨r, o2⟩ := R
      simp only at C h ⊢
      by_cases c : ((if (j == 0) = true then (0 : UInt64) else if (q == k) = true then 0 else if (r == 0) = true then 0 else bget t r) == 7) = true
      case neg => rw [ite_eq_right c] at h; exact absurd rfl h
      rw [ite_eq_left c] at h ⊢
      have j0 : j ≠ 0 := by intro x; rw [ite_eq_left (bt x)] at c; exact absurd c (by decide)
      rw [ite_eq_right (bn j0)] at c
      have q0 : q ≠ k := by intro x; rw [ite_eq_left (bt x)] at c; exact absurd c (by decide)
      rw [ite_eq_right (bn q0)] at c
      have r0 : r ≠ 0 := by intro x; rw [ite_eq_left (bt x)] at c; exact absurd c (by decide)
      rw [ite_eq_right (bn r0)] at c
      have r7 : bget t r = 7 := by simpa using c
      obtain ⟨w, g1, g2, g3, g4, g5, g6⟩ := A j0
      obtain ⟨w2, u1, u2, u3, u4⟩ := C g4 r0
      obtain ⟨v1, v2, v3, v4⟩ := tok1 L r7 (by decide) (by decide) (by decide)
      have hd2 : t.drop r.toNat = 7 :: t.drop (r + 1).toNat := by rw [drop_cons' v1, ← BufL.bget_eq_getD, r7, v3]
      obtain ⟨w3, x1, x2, x3, x4⟩ := t365_ok L hB hs he n f q (r + 1) _ (by omega) (by omega) g6 h
      refine ⟨[6] ++ w ++ w2 ++ [7] ++ w3, ?_, by rw [x2, u2, g2]; simp [bpush], by omega, x4⟩
      rw [hd]; simp only [cgrp, g1, Option.bind_some, u1, hd2]
      rw [ite_eq_right (fun x => q0 (UInt64.toNat_inj.1 x)), x1]; rfl
    · rw [ite_eq_right (bn k6)]
      refine ⟨[], ?_, by simp, Nat.le_refl _, hi⟩
      unfold cgrp; split
      · rename_i e; cases e
      · rename_i _ _ _ ts _ _ e; exact absurd ((headDrop (by decide)).1 (by rw [e]; rfl)) k6
      · rfl

/-- the constructors of an `inductive` from `i` on -/
theorem t326_eq {t : Buf} (L : t.length < 16777216) (hB : By t) : ∀ (n f : Nat) (i : UInt64) (o : Buf), i.toNat ≤ t.length →
    t.length - i.toNat < f → (t326 n t i o).1 ≠ 0 → ∃ w : List UInt64, (t326 n t i o).2 = o ++ w ∧
      (t326 n t i o).1.toNat ≤ t.length ∧ i.toNat ≤ (t326 n t i o).1.toNat ∧ bars f (t.drop i.toNat) = some (w, t.drop (t326 n t i o).1.toNat)
  | 0, _, _, _, _, _, h => by simp [t326] at h
  | _ + 1, 0, _, _, _, h, _ => by omega
  | n + 1, f + 1, i, o, hi, h1, h => by
    simp only [t326] at h ⊢
    by_cases h18 : bget t i = 18
    · obtain ⟨b1, b2, b3, b4⟩ := tok1 L h18 (by decide) (by decide) (by decide)
      have hd : t.drop i.toNat = 18 :: t.drop (i + 1).toNat := by rw [drop_cons' b1, ← BufL.bget_eq_getD, h18, b3]
      rw [ite_eq_left (bt h18)] at h ⊢
      by_cases c : ((if (t0 t (i + 1) == 0) = true then 0 else bget t (i + 1)) == 14) = true
      case neg => rw [ite_eq_right c] at h; exact absurd rfl h
      rw [ite_eq_left c] at h ⊢
      have h0 : t0 t (i + 1) ≠ 0 := by intro x; rw [ite_eq_left (bt x)] at c; exact absurd c (by decide)
      rw [ite_eq_right (bn h0)] at c
      have k14 : bget t (i + 1) = 14 := by simpa using c
      have hl := pos_lt (by rw [k14]; exact w14)
      rcases tok0 L hl with ⟨h0', -⟩ | ⟨-, a1, a2, a3, a4⟩
      · exact absurd h0' h0
      have A := t365_ok L hB a1 a2 16777216 ((t.drop (t0 t (i + 1)).toNat).length + 1) 1 (t0 t (i + 1)) (t6 16777216 t (i + 1) (t0 t (i + 1)) o) a2 (by simp) (by decide)
      generalize t365 16777216 t (i + 1) (t0 t (i + 1)) 1 (t0 t (i + 1)) (t6 16777216 t (i + 1) (t0 t (i + 1)) o) = R at A h ⊢
      obtain ⟨j, r⟩ := R
      simp only at A h ⊢
      by_cases j0 : j = 0
      · rw [ite_eq_left (bt j0)] at h; exact absurd rfl h
      rw [ite_eq_right (bn j0)] at h ⊢
      obtain ⟨w, g1, g2, g3, g4⟩ := A j0
      obtain ⟨w', c1, c2, c3, c4⟩ := t326_eq L hB n f j r g4 (by omega) h
      refine ⟨slice t (i + 1).toNat (t0 t (i + 1)).toNat ++ w ++ w', ?_, c2, by omega, ?_⟩
      · rw [c1, g2, t6_eq _ t _ _ _ L a2 (by omega) (by omega)]; simp
      · rw [hd]; simp only [bars, a3, Option.bind_some]
        rw [ite_eq_right (by rw [a4, k14]; decide)]
        simp only [UInt64.reduceToNat] at g1
        rw [g1, Option.bind_some, c4]; rfl
    · rw [ite_eq_right (bn h18)]
      refine ⟨[], by simp, hi, Nat.le_refl _, ?_⟩
      unfold bars; split
      · rename_i f' ts _ e; exact absurd ((headDrop w18).1 (by rw [e]; rfl)) h18
      · rfl

theorem opt_len (a : List UInt64) (h : 2 ≤ a.length) : (opt a).length ≤ 8 * a.length := by
  unfold opt; split
  · simp; omega
  · split
    · rename_i x; rcases x with rfl | rfl <;> decide
    · omega
theorem name_len {ts a r : List UInt64} (hs : splitTok ts = some (a, r)) (h14 : a.head? = some 14) : 2 ≤ a.length := by
  cases ts with
  | nil => simp [splitTok] at hs
  | cons k l =>
    have : k = 14 := by simpa [h14] using (splitTok_head hs).symm
    subst this
    simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hs
    obtain ⟨m, r', b1, b2, -⟩ := hs
    cases m with
    | nil => exact absurd rfl (identTok_ne b1)
    | cons _ _ => rw [← b2]; simp
theorem cty_len {ts w r : List UInt64} (h : cty ts = some (w, r)) : w.length + 10 * r.length ≤ 10 * ts.length := by
  have one : ∀ (ts w r : List UInt64), ((splitTok ts).bind fun (a, r) => if a = [3] ∨ a = [38] ∨ (a.head? = some 14 ∧ a ≠ OPTW) then some (a, r) else if a = [113] then some (bool 113, r) else none) = some (w, r) →
      w.length + 10 * r.length ≤ 10 * ts.length := by
    intro ts w r h
    obtain ⟨⟨a, r'⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have hl := congrArg List.length (splitTok_app hs); rw [List.length_append] at hl
    have ha := splitTok_len hs
    dsimp only at h; split at h
    · cases h; omega
    · split at h
      · cases h; simp [bool]; omega
      · cases h
  unfold cty at h; dsimp only at h; split at h
  · rename_i a r' hs
    split at h
    · obtain ⟨⟨w', r2⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      have hl := congrArg List.length (splitTok_app hs); rw [List.length_append] at hl
      have ha := splitTok_len hs
      have := one _ _ _ h1; simp; omega
    · exact one _ _ _ h
  · cases h
theorem cnms_len (c : List UInt64) : ∀ (f k k' : Nat) (ts w r : List UInt64), k ≤ 10 → cnms c f k ts = some (k', w, r) → k' ≤ 10 ∧ w.length + 10 * r.length + c.length * (10 - k') ≤ 10 * ts.length + c.length * (10 - k)
  | 0, _, _, _, _, _, _, h => by simp [cnms] at h
  | f + 1, k, k', ts, w, r, hk, h => by
    simp only [cnms] at h
    obtain ⟨⟨a, r0⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have hl := congrArg List.length (splitTok_app hs); rw [List.length_append] at hl
    have ha := splitTok_len hs
    dsimp only at h; split at h
    · cases h; simp; omega
    split at h
    · rename_i x
      obtain ⟨⟨k2, w', r2⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      have := cnms_len c f _ _ _ _ _ (by omega) h1
      have a2 := name_len hs x.1
      have e : 10 - k = (10 - (k + 1)) + 1 := by omega
      rw [e, Nat.mul_succ]
      refine ⟨this.1, ?_⟩
      have := this.2
      simp only [List.length_append, fldN, List.length_dropLast, List.length_cons, List.length_nil]; omega
    · cases h
theorem cgrp_len (c : List UInt64) : ∀ (f k : Nat) (ts w r : List UInt64), k ≤ 10 → cgrp c f k ts = some (w, r) → w.length + 10 * r.length ≤ 10 * ts.length + c.length * (10 - k)
  | 0, _, _, _, _, _, h => by simp [cgrp] at h
  | f + 1, k, ts, w, r, hk, h => by
    unfold cgrp at h; split at h
    · rename_i e; cases e
    · rename_i f' _ ts' e; cases e
      obtain ⟨⟨k', w1, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨w2, r2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h h2; split at h
      · split at h
        · cases h
        obtain ⟨⟨w3, r3⟩, h3, he⟩ := Option.map_eq_some_iff.1 h
        cases he
        have a1 := cnms_len c _ _ _ _ _ _ hk h1
        have a2 := cty_len h2
        have a3 := cgrp_len c f _ _ _ _ a1.1 h3
        simp only [List.length_append, List.length_cons, List.length_nil] at a2 ⊢; omega
      · cases h
    · cases h; simp

theorem bars_len : ∀ (f : Nat) (ts w r : List UInt64), bars f ts = some (w, r) → w.length + 10 * r.length ≤ 10 * ts.length
  | 0, ts, w, r, h => by simp [bars] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | f + 1, ts, w, r, h => by
    unfold bars at h; split at h
    · rename_i f' r0 e; cases e
      obtain ⟨⟨a, r1⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
      have hl := congrArg List.length (splitTok_app hs); rw [List.length_append] at hl
      dsimp only at h; split at h
      · cases h
      obtain ⟨⟨w1, r2⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨w2, r3⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      have a1 := cgrp_len _ _ _ _ _ _ (by decide) h1
      have a2 := bars_len f _ _ _ h2
      simp only [List.length_append, List.length_cons] at a1 a2 ⊢; omega
    · cases h; simp

/-! ### `true`, `false`, `Bool` -/
theorem gt110 {k : UInt64} : 110 < k ↔ 111 ≤ k := by rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; simp; omega
theorem lt114 {k : UInt64} : k < 114 ↔ k ≤ 113 := by rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; simp; omega
theorem gt115 {k : UInt64} : 115 < k ↔ 116 ≤ k := by rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; simp; omega
/-- `t346`: the classes after `deriving` -/
theorem t346_eq {t : Buf} (L : t.length < 16777216) : ∀ (n f : Nat) (i z : UInt64), i.toNat ≤ t.length → t.length - i.toNat < n → t.length - i.toNat < f →
    (t346 n t i z).1 = 0 ∨ ∃ (j z' : UInt64), t346 n t i z = (j, z') ∧ i.toNat < j.toNat ∧ j.toNat ≤ t.length ∧ classes f (t.drop i.toNat) z = some (z', t.drop j.toNat)
  | 0, _, _, _, _, h, _ => by omega
  | n + 1, f, i, z, hi, hn, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t346, beq_iff_eq]
    by_cases hk : 117 ≤ bget t i ∧ bget t i ≤ 120
    · have e : (if 116 < bget t i then (if bget t i < 121 then k1 else 0) else (0 : UInt64)) = 1 := by
        have a := UInt64.le_iff_toNat_le.1 hk.1; have b := UInt64.le_iff_toNat_le.1 hk.2
        simp only [UInt64.reduceToNat] at a b
        rw [ite_eq_left (by rw [UInt64.lt_iff_toNat_lt]; simp; omega), ite_eq_left (by rw [UInt64.lt_iff_toNat_lt]; simp; omega)]; rfl
      have hl : i.toNat < t.length := pos_lt (by intro q; rw [q] at hk; exact absurd hk.1 (by decide))
      have i1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
      have d : t.drop i.toNat = bget t i :: t.drop (i + 1).toNat := by rw [drop_cons' hl, ← BufL.bget_eq_getD, i1]
      rw [e, ite_eq_left rfl, d]
      simp only [classes, ite_eq_left hk]
      have ez : (if bget t i = 117 then (116 : UInt64) else if bget t i = 118 then (if z = 116 then 116 else 118) else z) = if bget t i = 117 then 116 else if bget t i = 118 ∧ z ≠ 116 then 118 else z := by
        by_cases a : bget t i = 118 <;> by_cases b : z = 116 <;> simp [a, b]
      rw [ez]
      generalize (if bget t i = 117 then (116 : UInt64) else if bget t i = 118 ∧ z ≠ 116 then 118 else z) = z1
      by_cases h15 : bget t (i + 1) = 15
      · have hl1 : (i + 1).toNat < t.length := pos_lt (by rw [h15]; decide)
        have i2 : (i + 2).toNat = i.toNat + 2 := add2 (by omega)
        have d1 : t.drop (i + 1).toNat = 15 :: t.drop (i + 2).toNat := by rw [drop_cons' hl1, ← BufL.bget_eq_getD, h15, i1, i2]
        rw [ite_eq_left h15, d1]
        rcases t346_eq L n f (i + 2) z1 (by omega) (by omega) (by omega) with h | ⟨j, z', h1, h2, h3, h4⟩
        · exact .inl h
        · exact .inr ⟨j, z', h1, by omega, h3, h4⟩
      · rw [ite_eq_right h15]
        refine .inr ⟨i + 1, z1, rfl, by omega, by omega, ?_⟩
        split
        · rename_i r1 e1; exfalso; apply h15; apply (headDrop (t := t) (e := i + 1) (k := 15) (by decide)).1; rw [e1]; rfl
        · rfl
    · have e : ¬ (if 116 < bget t i then (if bget t i < 121 then k1 else 0) else (0 : UInt64)) = 1 := by
        intro e; apply hk; rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]
        by_cases a : 116 < bget t i
        · by_cases b : bget t i < 121
          · rw [UInt64.lt_iff_toNat_lt] at a b; simp only [UInt64.reduceToNat] at a b ⊢; omega
          · rw [ite_eq_left a, ite_eq_right b] at e; exact absurd e (by decide)
        · rw [ite_eq_right a] at e; exact absurd e (by decide)
      rw [ite_eq_right e]; exact .inl rfl
/-- the end of an enum -/
theorem derive_eq {F : Nat} (hF : F = 16777216) {t : Buf} (L : t.length < 16777216) (y : UInt64) (hy : y.toNat ≤ t.length) :
    (if (bget t y == 116) = true then t346 F t (y + 1) 106 else (y, k0 + 106)).1 = 0 ∨
    ∃ j z : UInt64, (if (bget t y == 116) = true then t346 F t (y + 1) 106 else (y, k0 + 106)) = (j, z) ∧ j ≠ 0 ∧ (y.toNat ≤ j.toNat ∧ j.toNat ≤ t.length) ∧ derive (t.drop y.toNat) = some (z, t.drop j.toNat) := by
  by_cases h : bget t y = 116
  · rw [ite_eq_left (bt h)]
    have hl : y.toNat < t.length := pos_lt (by rw [h]; decide)
    have y1 : (y + 1).toNat = y.toNat + 1 := add1 (by omega)
    have d : t.drop y.toNat = 116 :: t.drop (y + 1).toNat := by rw [drop_cons' hl, ← BufL.bget_eq_getD, h, y1]
    rcases t346_eq L F ((t.drop (y + 1).toNat).length + 1) (y + 1) 106 (by omega) (by omega) (by simp) with g | ⟨j, z, g1, g2, g3, g4⟩
    · exact .inl g
    · exact .inr ⟨j, z, g1, by intro e; rw [e] at g2; simp at g2, by omega, by rw [d]; exact g4⟩
  · rw [ite_eq_right (bn h)]
    by_cases y0 : y = 0
    · exact .inl y0
    refine .inr ⟨y, 106, rfl, y0, ⟨Nat.le_refl _, hy⟩, ?_⟩
    unfold derive; split
    · rename_i r e; exfalso; apply h; apply (headDrop (t := t) (e := y) (k := 116) (by decide)).1; rw [e]; rfl
    · rfl
theorem bB {k : UInt64} (h : 111 ≤ k ∧ k ≤ 113) : (if 110 < k then (if k < 114 then k1 else 0) else (0 : UInt64)) = 1 := by
  rw [ite_eq_left (gt110.2 h.1), ite_eq_left (lt114.2 h.2)]; rfl
theorem bB' {k : UInt64} (h : ¬ (111 ≤ k ∧ k ≤ 113)) : ¬ ((if 110 < k then (if k < 114 then k1 else 0) else (0 : UInt64)) == 1) = true := by
  by_cases a : 110 < k
  · rw [ite_eq_left a, ite_eq_right (fun b => h ⟨gt110.1 a, lt114.1 b⟩)]; decide
  · rw [ite_eq_right a]; decide
theorem bool_eq {k : UInt64} {o : Buf} (h : 111 ≤ k ∧ k ≤ 113) : (if (k == 113) = true then t330 o else t331 k o) = o ++ bool k := by
  have : k = 111 ∨ k = 112 ∨ k = 113 := by
    obtain ⟨a, b⟩ := h; rw [UInt64.le_iff_toNat_le] at a b; simp at a b
    rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, ← UInt64.toNat_inj]; simp; omega
  rcases this with rfl | rfl | rfl <;> simp [t330, t331, bool, bpush]
theorem bool_len (k : UInt64) : (bool k).length ≤ 10 := by unfold bool; split <;> (try split) <;> simp

/-- where the constructors end does not depend on the output -/
theorem ifg {α γ : Type} (f : α → γ) {c : Prop} [Decidable c] {a a' b b' : α} (h1 : f a = f a') (h2 : f b = f b') : f (if c then a else b) = f (if c then a' else b') := by
  by_cases h : c <;> simp [h, h1, h2]
theorem t362_fst (t : Buf) (i : UInt64) (o o' : Buf) : (t362 t i o).1 = (t362 t i o').1 :=
  ifg Prod.fst rfl (ifg Prod.fst rfl (ifg Prod.fst rfl (ifg Prod.fst rfl rfl)))
theorem t363_fst (t : Buf) (i : UInt64) (o o' : Buf) : (t363 t i o).1 = (t363 t i o').1 :=
  ifg Prod.fst (t362_fst t _ _ _) (t362_fst t _ _ _)
theorem t364_fst : ∀ (n : Nat) (t : Buf) (s e k i : UInt64) (o o' : Buf), ((t364 n t s e k i o).1, (t364 n t s e k i o).2.1) = ((t364 n t s e k i o').1, (t364 n t s e k i o').2.1)
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, t, s, e, k, i, o, o' => ifg (fun x : UInt64 × UInt64 × Buf => (x.1, x.2.1)) rfl (ifg (fun x : UInt64 × UInt64 × Buf => (x.1, x.2.1)) (t364_fst n t s e _ _ _ _) rfl)
theorem t365_fst : ∀ (n : Nat) (t : Buf) (s e k i : UInt64) (o o' : Buf), (t365 n t s e k i o).1 = (t365 n t s e k i o').1
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, t, s, e, k, i, o, o' => by
    simp only [t365]; refine ifg Prod.fst ?_ rfl
    have a := t364_fst 16777216 t s e k (i + 1) (t26 o 6) (t26 o' 6)
    generalize t364 16777216 t s e k (i + 1) (t26 o 6) = R at a ⊢
    generalize t364 16777216 t s e k (i + 1) (t26 o' 6) = R' at a ⊢
    obtain ⟨j, q, o1⟩ := R; obtain ⟨j', q', o1'⟩ := R'
    simp only [Prod.mk.injEq] at a; obtain ⟨rfl, rfl⟩ := a
    have c := t363_fst t j o1 o1'
    dsimp only
    generalize t363 t j o1 = R at c ⊢
    generalize t363 t j o1' = R' at c ⊢
    obtain ⟨r, o2⟩ := R; obtain ⟨r', o2'⟩ := R'
    dsimp only at c ⊢; subst c
    exact ifg Prod.fst (t365_fst n t s e _ _ _ _) rfl
theorem t326_fst : ∀ (n : Nat) (t : Buf) (i : UInt64) (o o' : Buf), (t326 n t i o).1 = (t326 n t i o').1
  | 0, _, _, _, _ => rfl
  | n + 1, t, i, o, o' => by
    simp only [t326]; refine ifg Prod.fst (ifg Prod.fst ?_ rfl) rfl
    have c := t365_fst 16777216 t (i + 1) (t0 t (i + 1)) 1 (t0 t (i + 1)) (t6 16777216 t (i + 1) (t0 t (i + 1)) o) (t6 16777216 t (i + 1) (t0 t (i + 1)) o')
    generalize t365 16777216 t (i + 1) (t0 t (i + 1)) 1 (t0 t (i + 1)) (t6 16777216 t (i + 1) (t0 t (i + 1)) o) = R at c ⊢
    generalize t365 16777216 t (i + 1) (t0 t (i + 1)) 1 (t0 t (i + 1)) (t6 16777216 t (i + 1) (t0 t (i + 1)) o') = R' at c ⊢
    obtain ⟨j, r⟩ := R; obtain ⟨j', r'⟩ := R'
    dsimp only at c ⊢; subst c
    exact ifg Prod.fst rfl (t326_fst n t j _ _)

/-- a word between `a` and `b` occurs: `t333` -/
theorem t333_eq {t : Buf} {a b l u : UInt64} (ab : ∀ k : UInt64, (a < k ∧ k < b) ↔ (l ≤ k ∧ k ≤ u)) (L : t.length < 16777216) : ∀ (n f : Nat) (i : UInt64), i.toNat ≤ t.length → t.length - i.toNat < n → t.length - i.toNat < f →
    (t333 n t i a b == 1) = has l u f (t.drop i.toNat)
  | 0, _, _, _, h, _ => by omega
  | n + 1, f, i, hi, hn, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize L).1 hlt
      simp only [t333, ite_eq_left hlt, has]
      rcases tok0 L hl with ⟨n0, b0⟩ | ⟨n0, a1, a2, a3, a4⟩
      · rw [ite_eq_left (bt n0), b0]; rfl
      · rw [ite_eq_right (bn n0), a3]
        have hd0 : (slice t i.toNat (t0 t i).toNat).headD 0 = bget t i := by rw [List.headD_eq_head?_getD, a4]; rfl
        dsimp only; rw [hd0]
        by_cases hb : l ≤ bget t i ∧ bget t i ≤ u
        · obtain ⟨p, q⟩ := (ab _).2 hb
          rw [ite_eq_left p, ite_eq_left q]; simp [hb.1, hb.2, k1]
        · have e : ¬ ((if a < bget t i then (if bget t i < b then k1 else 0) else (0 : UInt64)) == 1) = true := by
            intro e; apply hb; rw [← ab]
            by_cases p : a < bget t i
            · by_cases q : bget t i < b
              · exact ⟨p, q⟩
              · rw [ite_eq_left p, ite_eq_right q] at e; exact absurd e (by decide)
            · rw [ite_eq_right p] at e; exact absurd e (by decide)
          rw [ite_eq_right e, t333_eq ab L n f _ a2 (by omega) (by omega)]
          have : (decide (l ≤ bget t i) && decide (bget t i ≤ u)) = false := by simpa using hb
          rw [this]; rfl
    · have hi' : t.length ≤ i.toNat := by have := (not_congr (lt_bsize L)).1 hlt; omega
      simp only [t333, ite_eq_right hlt, has]
      rw [List.drop_eq_nil_of_le hi']; rfl

theorem btw {a b l u : UInt64} (h1 : l.toNat = a.toNat + 1) (h2 : b.toNat = u.toNat + 1) (k : UInt64) : (a < k ∧ k < b) ↔ (l ≤ k ∧ k ≤ u) := by
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; omega

/-- `t347` with its fuel as a variable -/
def enF (F : Nat) (t : Buf) (e : UInt64) (o : Buf) : UInt64 × Buf :=
  let a := t0 t e;
  if (if bget t e == 14 then a else 0) == 0 then (0, o)
  else
    let b := if bget t a == 106 then a + 1 else a;
    let (y, r0) := t326 F t b bnew;
    let (j, z) := if bget t y == 116 then t346 F t (y + 1) 106 else (y, k0 + 106);
    let d := if bget t y == 116 then if bsize r0 < 16777216 then t333 F r0 0 5 7 else 1 else 0;
    if (if y == 0 then 14 else if j == 0 then 14 else if d == 1 then 14 else if j < bsize t then (if t392 (bget t j) == 1 then 0 else 14) else k0) == 14 then (0, o)
    else
      let (_, r) := t326 F t b (t26 (t6 F t e a (t26 o 107)) z);
      (j, r)
theorem t347_F (t : Buf) (e : UInt64) (o : Buf) : t347 t e o = enF 16777216 t e o := rfl
/-- `t347`: an enum -/
theorem enF_eq {F : Nat} (hF : F = 16777216) {t : Buf} (L : t.length < 16777216) (hB : By t) {e : UInt64} (he : e.toNat ≤ t.length) (o : Buf) :
    (enF F t e o).1 = 0 ∨ ∃ (j : UInt64) (r nm r2 w' r3 : List UInt64) (z : UInt64), enF F t e o = (j, r) ∧ j ≠ 0 ∧ e.toNat < j.toNat ∧ j.toNat ≤ t.length ∧ splitTok (t.drop e.toNat) = some (nm, r2) ∧
      bars ((t.drop e.toNat).length + 1) (if r2.head? = some 106 then r2.tail else r2) = some (w', r3) ∧ derive r3 = some (z, t.drop j.toNat) ∧ nm.head? = some 14 ∧ (t.drop j.toNat = [] ∨ DsSpec.first (t.drop j.toNat) = true) ∧ ¬ drops r3 w' ∧
      r = o ++ ([107] ++ nm ++ [z] ++ w') := by
  unfold enF; dsimp only
  by_cases n14 : bget t e = 14
  rotate_left
  · rw [ite_eq_right (bn n14), ite_eq_left (show ((0 : UInt64) == 0) = true by decide)]; exact .inl rfl
  rw [ite_eq_left (bt n14)]
  have hel := pos_lt (by rw [n14]; exact w14)
  rcases tok0 L hel with ⟨n0, -⟩ | ⟨n0, b1, b2, b3, b4⟩
  · rw [n0, ite_eq_left (show ((0 : UInt64) == 0) = true by decide)]; exact .inl rfl
  generalize hA : t0 t e = A at *
  rw [ite_eq_right (bn n0)]
  have hB : ∃ B : UInt64, (if (bget t A == 106) = true then A + 1 else A) = B ∧ B.toNat ≤ t.length ∧ e.toNat < B.toNat ∧
      (if (t.drop A.toNat).head? = some 106 then (t.drop A.toNat).tail else t.drop A.toNat) = t.drop B.toNat := by
    by_cases w : bget t A = 106
    · have hAl := pos_lt (by rw [w]; decide)
      have A1 : (A + 1).toNat = A.toNat + 1 := add1 (by omega)
      exact ⟨A + 1, by rw [ite_eq_left (bt w)], by omega, by omega, by
        rw [ite_eq_left ((headDrop (by decide)).2 w), List.tail_drop, A1]⟩
    · exact ⟨A, by rw [ite_eq_right (bn w)], by omega, by omega, by rw [ite_eq_right (fun q => w ((headDrop (by decide)).1 q))]⟩
  obtain ⟨B, hB1, hB2, hB3, hB4⟩ := hB
  rw [hB1, t6_eq _ t _ _ _ L b2 (by omega) (by omega)]
  have C1 := t326_eq L hB F ((t.drop e.toNat).length + 1) B bnew hB2 (by simp; omega)
  generalize hR : t326 F t B bnew = R at C1 ⊢
  obtain ⟨y, r0⟩ := R
  dsimp only at C1 ⊢
  by_cases y0 : y = 0
  · rw [ite_eq_left (bt y0)]; exact .inl rfl
  rw [ite_eq_right (bn y0)]
  obtain ⟨w, c1, c2, c3, c4⟩ := C1 y0
  have D0 := derive_eq hF L y c2
  generalize (if (bget t y == 116) = true then t346 F t (y + 1) 106 else (y, k0 + 106)) = q0 at D0 ⊢
  obtain ⟨j, z⟩ := q0
  dsimp only at D0 ⊢
  rcases D0 with D | ⟨j', z', D, D1, D2, D3⟩
  · rw [ite_eq_left (bt D), ite_eq_left (show ((14 : UInt64) == 14) = true by decide)]; exact .inl rfl
  cases D
  rw [ite_eq_right (bn D1)]
  have hr0 : r0 = w := by simpa [bnew] using c1
  subst hr0
  have rl : r0.length < 2 ^ 32 := by have := bars_len _ _ _ _ c4; simp at this; omega
  have sr : (bsize r0).toNat = r0.length := by simp [bsize]; omega
  by_cases dd : ((if (bget t y == 116) = true then if bsize r0 < 16777216 then t333 F r0 0 5 7 else 1 else 0) == 1) = true
  · rw [ite_eq_left dd]; exact .inl rfl
  rw [ite_eq_right dd]
  have nd : ¬ drops (t.drop y.toNat) r0 := by
    rintro ⟨q1, q2⟩; apply dd
    rw [ite_eq_left (bt ((headDrop (by decide)).1 q1))]
    by_cases sm : bsize r0 < 16777216
    · rw [ite_eq_left sm]
      have sm' : r0.length < 16777216 := by rw [UInt64.lt_iff_toNat_lt, sr] at sm; simpa using sm
      rw [t333_eq (l := 6) (u := 6) (btw rfl rfl) sm' F (r0.length + 1) 0 (by simp) (by simp; omega) (by simp)]; simpa using q2
    · rw [ite_eq_right sm]; rfl
  by_cases j14 : (if j < bsize t then (if (t392 (bget t j) == 1) = true then (0 : UInt64) else 14) else k0) = 14
  · rw [ite_eq_left (bt j14)]; exact .inl rfl
  rw [ite_eq_right (bn j14)]
  have jf : t.drop j.toNat = [] ∨ DsSpec.first (t.drop j.toNat) = true := by
    by_cases jl : j < bsize t
    · rw [ite_eq_left jl] at j14
      by_cases k : (t392 (bget t j) == 1) = true
      · exact .inr (DsSpec.t392_ok t j (by rw [eq_of_beq k]; decide) D2.2)
      · rw [ite_eq_right k] at j14; exact absurd rfl j14
    · exact .inl (List.drop_eq_nil_of_le (by have := mt (lt_bsize L).2 jl; omega))
  obtain ⟨w2, d1, -, -, d4⟩ := t326_eq L hB F ((t.drop e.toNat).length + 1) B
    (bpush (bpush o 107 ++ slice t e.toNat A.toNat) z) hB2 (by simp; omega) (by rw [t326_fst F t B _ bnew, hR]; exact y0)
  have dy : t.drop (t326 F t B (bpush (bpush o 107 ++ slice t e.toNat A.toNat) z)).1.toNat = t.drop y.toNat := by rw [c4] at d4; exact (Prod.mk.inj (Option.some.inj d4)).2.symm
  refine .inr ⟨j, _, _, _, w2, _, z, rfl, D1, by omega, D2.2, b3, by rw [hB4]; exact d4, by rw [dy]; exact D3, by rw [b4, n14], jf, by
    rw [dy, show w2 = r0 by rw [c4] at d4; exact (Prod.mk.inj (Option.some.inj d4)).1.symm]; exact nd, by rw [d1]; simp [bpush]⟩

theorem t161_sound {t : Buf} (L : t.length < 16777216) (hB : By t) : ∀ (n f : Nat) (i : UInt64) (c w : Bool) (o : Buf), i.toNat ≤ t.length →
    t.length - i.toNat < f → (w = true → ∃ g, t.length - i.toNat < g ∧ isWith g (t.drop i.toNat) = true) →
    t161 n t i ((if c then 1 else 0) + (if w then 2 else 0)) o ≠ [] →
    ∃ r, go f (t.drop i.toNat) c w = some r ∧ t161 n t i ((if c then 1 else 0) + (if w then 2 else 0)) o = o ++ r
  | 0, _, _, _, _, _, _, _, _, h => by simp [t161, bnew] at h
  | _ + 1, 0, _, _, _, _, _, h, _, _ => by omega
  | n + 1, f + 1, i, c, w, o, hi, h1, hw, h => by
    have nb : ¬ (bnew ≠ []) := by simp [bnew]
    simp only [t161] at h ⊢
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize L).1 hlt
      rw [ite_eq_left hlt] at h ⊢
      rcases tok0 L hl with ⟨h0, a⟩ | ⟨h0, a1, a2, a3, a4⟩
      · rw [ite_eq_left (bt h0)] at h; exact absurd h nb
      rw [ite_eq_right (bn h0)] at h ⊢
      have hne : t.drop i.toNat ≠ [] := by intro e; have := congrArg List.length e; simp at this; omega
      simp only [go, hne, ite_false, a3, Option.bind_some, a4]
      by_cases h14 : bget t i = 14
      · have a5 := id_len L hl h14 h0
        generalize he : t0 t i = e at *
        rw [ite_eq_left (bt h14)] at h ⊢
        rw [q_and] at h ⊢
        rw [ite_eq_left (show some (bget t i) = some 14 by rw [h14])]
        have ia : (i + (if c then (1 : UInt64) else 0)).toNat = i.toNat + (if c then 1 else 0) := by
          cases c
          · simp
          · exact add1 (by omega)
        have sl : ∀ e' : Nat, i.toNat + 1 ≤ e' → e' ≤ t.length → i.toNat < e' →
            slice t (i.toNat + (if c then 1 else 0)) e' = if c then (slice t i.toNat e').tail else slice t i.toNat e' := by
          intro e' _ h2 h3; cases c
          · rfl
          · exact slice_tail h3 h2
        have dl : ∀ l : List UInt64, l.tail.dropLast = l.dropLast.tail := by
          intro l; match l with
          | [] => rfl
          | [_] => rfl
          | _ :: _ :: _ => rfl
        have isi : ((i + if c = true then (1 : UInt64) else 0) == i) = !c := by
          cases c
          · simp
          · simp only [ite_true, Bool.not_true, beq_eq_false_iff_ne, ne_eq]; intro x; have := congrArg UInt64.toNat x; rw [add1 (by omega)] at this; omega
        simp only [headDrop w55]
        by_cases h55 : bget t e = 55
        · have hel := pos_lt (by rw [h55]; exact w55)
          have e1 : (e + 1).toNat = e.toNat + 1 := add1 (by omega)
          have em : (e - 1).toNat = e.toNat - 1 := by
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
          rw [ite_eq_left (bt h55), q_or] at h ⊢
          rw [ite_eq_left h55, List.tail_drop, ← e1]
          obtain ⟨r, g1, g2⟩ := t161_sound L hB n f (e + 1) true w _ (by omega) (by omega) (fun hw' => by
            obtain ⟨g, k1, k2⟩ := hw hw'
            cases g with
            | zero => omega
            | succ g =>
              simp only [isWith, a3, a4, h14, headDrop w55, h55, ite_true, Bool.and_eq_true, List.tail_drop, ← e1] at k2
              exact ⟨g, by omega, k2.2⟩) h
          have nO : ∀ x : List UInt64, (if x = OPTW then (1 : UInt64) else if x = NONEW then 2 else if x = SOMEW then 3 else 0) = 1 ↔ x = OPTW := by
            intro x; split
            · simp_all
            · split
              · simp_all
              · split <;> simp_all
          have T : (if ((if ((i + if c = true then (1 : UInt64) else 0) == i) = true then t360 t i e else 0) == 1) = true then t260 5 7628005835278 o
              else t6 16777216 t (i + if c = true then (1 : UInt64) else 0) (e - 1) o) = o ++ (if c then (slice t i.toNat e.toNat).tail else if slice t i.toNat e.toNat = OPTW then ON else slice t i.toNat e.toNat).dropLast := by
            rw [t6_eq _ t _ _ _ L (by omega) (by rw [ia, em]; split <;> omega) (by rw [em]; omega), ia, em, sl _ (by omega) (by omega) (by omega), slice_init (by omega) a2, isi]
            have q360 := t360_eq L hB hl h14 (by rw [he]; exact h0); rw [he] at q360
            cases c
            · rw [ite_eq_left (show ((!false) = true) by rfl), q360]
              by_cases x : slice t i.toNat e.toNat = OPTW
              · rw [ite_eq_left (bt ((nO _).2 x)), pkN]; simp [x, ON]
              · rw [ite_eq_right (fun z => x ((nO _).1 (beq_iff_eq.1 z)))]; simp [x]
            · simp [dl]
          rw [T] at g2 ⊢
          rw [g1, g2]
          exact ⟨_, rfl, by simp [bpush]⟩
        · rw [ite_eq_right (bn h55)] at h ⊢
          rw [ite_eq_right h55]
          have cp : (if ((i + if c = true then (1 : UInt64) else 0) == i) = true then t361 t (i + if c = true then (1 : UInt64) else 0) e o else t6 16777216 t (i + (if c then (1 : UInt64) else 0)) e o) =
              o ++ (if c then (slice t i.toNat e.toNat).tail else opt (slice t i.toNat e.toNat)) := by
            rw [t6_eq _ t _ _ _ L a2 (by rw [ia]; split <;> omega) (by omega), ia, sl _ (by omega) a2 a1, isi]
            have q361 := t361_eq L hB hl h14 (by rw [he]; exact h0) o; rw [he] at q361
            cases c
            · simpa using q361
            · simp
          rw [cp] at h ⊢
          cases w with
          | false =>
            rw [ite_eq_left ((q_lt c false).2 rfl)] at h ⊢
            obtain ⟨r, g1, g2⟩ := t161_sound L hB n f e false false _ a2 (by omega) (fun h => by cases h) h
            refine ⟨(if c then (slice t i.toNat e.toNat).tail else opt (slice t i.toNat e.toNat)) ++ r, ?_, ?_⟩
            · simp only [Bool.false_eq_true, ite_false, Option.bind_some, g1, Option.map_some]
            · rw [← List.append_assoc]; exact g2
          | true =>
            have hq : ¬ ((if c then (1 : UInt64) else 0) + (if true then 2 else 0) < 2) := fun e => by have := (q_lt c true).1 e; cases this
            rw [ite_eq_right hq] at h ⊢
            obtain ⟨g, k1, k2⟩ := hw rfl
            cases g with
            | zero => omega
            | succ g =>
              simp only [isWith, a3, a4, h14, headDrop w55, h55, ite_false, Bool.and_eq_true] at k2
              have k3 : t3 t e (t0 t e) = 1 := by
                have k2 := k2.2
                by_cases hel : e.toNat < t.length
                · rcases tok0 L hel with ⟨-, b⟩ | ⟨-, b1, b2, b3, -⟩
                  · rw [b] at k2; simp at k2
                  · rw [b3] at k2; rw [t3_eq t e _ L b1 b2]; simp at k2; rw [ite_eq_left k2]
                · rw [List.drop_eq_nil_of_le (by omega)] at k2; simp [splitTok] at k2
              obtain ⟨b1, b2, b3⟩ := with_at L a2 k3
              obtain ⟨r, g1, g2⟩ := t161_sound L hB n f (t0 t e) false false _ b2 (by omega) (fun h => by cases h) h
              refine ⟨(if c then (slice t i.toNat e.toNat).tail else opt (slice t i.toNat e.toNat)) ++ r, ?_, ?_⟩
              · rw [ite_eq_left rfl, b3, Option.map_some, Option.bind_some, g1]; rfl
              · rw [← List.append_assoc]; exact g2
      · have one : ∀ k : UInt64, k ≠ 5 → k ≠ 14 → ((slice t i.toNat (t0 t i).toNat = [k]) ↔ (bget t i = k)) := by
          intro k k5 k14
          constructor
          · intro e; rw [e] at a4; simpa using a4.symm
          · intro e; rw [drop_cons' hl, ← BufL.bget_eq_getD, e] at a3
            simp only [splitTok, k5, k14, ite_false, Option.some.injEq, Prod.mk.injEq] at a3; exact a3.1.symm
        have a5 := h14
        generalize he : t0 t i = e at *
        rw [ite_eq_right (bn h14)] at h ⊢
        rw [ite_eq_right (by simpa using h14)]
        rw [q_0] at h ⊢
        by_cases cw : (c || w) = true
        · rw [cw] at h; simp [bnew] at h
        rw [show (!(c || w)) = true by simpa using cw, ite_eq_left rfl] at h ⊢
        rw [ite_eq_right cw]
        have hd0 : (slice t i.toNat e.toNat).headD 0 = bget t i := by rw [List.headD_eq_head?_getD, a4]; rfl
        simp only [one 107 (by decide) (by decide), one 55 (by decide) (by decide), one 108 (by decide) (by decide), one 3 (by decide) (by decide),
          one 7 (by decide) (by decide), one 31 (by decide) (by decide), Option.some.injEq, headDrop w55, one 100 (by decide) (by decide), one 101 (by decide) (by decide), one 102 (by decide) (by decide), one 103 (by decide) (by decide), hd0]
        have CP : ∀ (o1 : Buf) (g : Buf → Buf) (z : List UInt64), (∀ l, g l = l ++ z) →
            t161 n t e 0 (g (t6 16777216 t i e o1)) ≠ [] → ∃ r, go f (t.drop e.toNat) false false = some r ∧
              t161 n t e 0 (g (t6 16777216 t i e o1)) = o1 ++ (slice t i.toNat e.toNat ++ z ++ r) := by
          intro o1 g z hg h
          rw [hg, t6_eq _ t _ _ _ L a2 (by omega)] at h ⊢
          any_goals omega
          obtain ⟨r, g1, g2⟩ := t161_sound L hB n f e false false _ a2 (by omega) (fun h => by cases h) h
          refine ⟨r, g1, ?_⟩
          have g2 : t161 n t e 0 _ = _ := g2
          rw [g2]; simp
        by_cases h107 : bget t i = 107
        · rw [ite_eq_left (bt h107)] at h ⊢
          rw [ite_eq_left h107]
          rw [t347_F] at h ⊢
          rcases enF_eq rfl L hB a2 o with D | ⟨j, r1, nm, r2, w', r3, z, D, D0, D1, D2, D3, D4, D5, D6, D7, D7', D8⟩
          · rw [ite_eq_left (bt D)] at h; exact absurd rfl h
          rw [D] at h ⊢; dsimp only at h ⊢
          rw [ite_eq_right (bn D0)] at h ⊢
          obtain ⟨r, g1, g2⟩ := t161_sound L hB n f j false false _ D2 (by omega) (fun h => by cases h) h
          have g2 : t161 n t j 0 _ = _ := g2
          rw [D3, Option.bind_some]; dsimp only
          rw [D4, Option.bind_some]; dsimp only
          rw [D5, Option.bind_some]; dsimp only
          rw [ite_eq_left ⟨D6, D7, D7'⟩]
          exact ⟨_, by rw [g1]; rfl, by rw [g2, D8]; simp⟩
        rw [ite_eq_right (bn h107)] at h ⊢
        rw [ite_eq_right h107]
        by_cases hdot : bget t i = 55 ∨ bget t i = 108
        · have hd1 : (if (bget t i == 55) = true then k1 else if (bget t i == 108) = true then 1 else 0) = 1 := by
            rcases hdot with q | q <;> rw [q] <;> rfl
          rw [hd1, ite_eq_left (show ((1 : UInt64) == 1) = true by decide)] at h ⊢
          rw [ite_eq_left hdot]
          obtain ⟨r, g1, g2⟩ := t161_sound L hB n f e true false _ a2 (by omega) (fun h => by cases h) h
          have g2 : t161 n t e 1 _ = _ := g2
          exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp [bpush]⟩
        have hd1 : (if (bget t i == 55) = true then k1 else if (bget t i == 108) = true then 1 else 0) = 0 := by
          rw [ite_eq_right (bn fun q => hdot (.inl q)), ite_eq_right (bn fun q => hdot (.inr q))]
        rw [hd1, ite_eq_right (show ¬ ((0 : UInt64) == 1) = true by decide)] at h ⊢
        rw [ite_eq_right hdot]
        by_cases h3 : (bget t i = 3 ∨ bget t i = 7) ∧ bget t e = 55
        · have hel := pos_lt (by rw [h3.2]; exact w55)
          have e1 : (e + 1).toNat = e.toNat + 1 := add1 (by omega)
          have hk : (if (bget t i == 3) = true then k1 else if (bget t i == 7) = true then 1 else 0) = 1 := by
            rcases h3.1 with q | q <;> rw [q] <;> rfl
          have hs : slice t i.toNat e.toNat = [bget t i] := by
            rcases h3.1 with q | q
            · rw [q]; exact (one 3 (by decide) (by decide)).2 q
            · rw [q]; exact (one 7 (by decide) (by decide)).2 q
          rw [ite_eq_left (bt h3.2), hk, ite_eq_left (show ((1 : UInt64) == 1) = true by decide)] at h ⊢
          rw [ite_eq_left h3, hs, List.tail_drop, ← e1]
          obtain ⟨r, g1, g2⟩ := t161_sound L hB n f (e + 1) false false _ (by omega) (by omega) (fun h => by cases h) h
          have g2 : t161 n t (e + 1) 0 _ = _ := g2
          exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp [bpush]⟩
        have hd3 : (if (bget t e == 55) = true then (if (bget t i == 3) = true then k1 else if (bget t i == 7) = true then 1 else 0) else 0) = 0 := by
          by_cases q : bget t e = 55
          · rw [ite_eq_left (bt q), ite_eq_right (bn fun q' => h3 ⟨.inl q', q⟩), ite_eq_right (bn fun q' => h3 ⟨.inr q', q⟩)]
          · rw [ite_eq_right (bn q)]
        rw [hd3, ite_eq_right (show ¬ ((0 : UInt64) == 1) = true by decide)] at h ⊢
        rw [ite_eq_right h3]
        by_cases hno : bget t e = 55 ∧ (bget t i = 5 ∨ bget t i = 31 ∨ bget t i = 101 ∨ bget t i = 103 ∨ 111 ≤ bget t i)
        · exfalso; revert h; rw [ite_eq_left (bt hno.1)]
          rcases hno.2 with q | q | q | q | q
          iterate 4 rw [q]; simp [bnew, k1]
          have q := gt110.2 q
          have n : ∀ k : UInt64, k ≤ 110 → ¬ (bget t i == k) = true := fun k hk e => by rw [beq_iff_eq.1 e] at q; exact absurd q (UInt64.not_lt.2 hk)
          rw [ite_eq_right (n 5 (by decide)), ite_eq_right (n 31 (by decide)), ite_eq_right (n 101 (by decide)), ite_eq_right (n 103 (by decide)), ite_eq_left q]
          simp [bnew]
        have hd4 : (if (bget t e == 55) = true then (if (bget t i == 5) = true then k1
            else if (bget t i == 31) = true then 1 else if (bget t i == 101) = true then 1 else if (bget t i == 103) = true then 1 else if 110 < bget t i then 1 else 0) else 0) = 0 := by
          by_cases q : bget t e = 55
          · simp only [q, true_and, not_or] at hno
            simp [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, mt gt110.1 hno.2.2.2.2]
          · rw [ite_eq_right (bn q)]
        rw [hd4, ite_eq_right (show ¬ ((0 : UInt64) == 1) = true by decide)] at h ⊢
        rw [ite_eq_right hno]
        by_cases h116 : 116 ≤ bget t i
        · rw [ite_eq_left (gt115.2 h116)] at h; exact absurd rfl h
        rw [ite_eq_right (mt gt115.1 h116)] at h ⊢
        rw [ite_eq_right h116]
        by_cases hb : 111 ≤ bget t i ∧ bget t i ≤ 113
        · rw [ite_eq_left (bt (bB hb))] at h ⊢
          rw [ite_eq_left hb]
          rw [bool_eq hb] at h ⊢
          obtain ⟨r, g1, g2⟩ := t161_sound L hB n f e false false _ a2 (by omega) (fun h => by cases h) h
          have g2 : t161 n t e 0 _ = _ := g2
          exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp⟩
        rw [ite_eq_right (bB' hb)] at h ⊢
        rw [ite_eq_right hb]
        by_cases h82 : bget t i = 100
        · rw [ite_eq_left (bt h82)] at h ⊢
          rw [ite_eq_left h82]
          rw [t160_eq L ((t.drop e.toNat).length + 1) e a2 (by simp)] at h ⊢
          generalize hv : isWith ((t.drop e.toNat).length + 1) (t.drop e.toNat) = b at h ⊢
          have hb : b = true → ∃ g, t.length - e.toNat < g ∧ isWith g (t.drop e.toNat) = true := fun e' =>
            ⟨_, by simp, hv.trans e'⟩
          have q : (if b then (1 : UInt64) else 0) + (if b then 1 else 0) = (if false then 1 else 0) + (if b then 2 else 0) := by
            cases b <;> decide
          have q2 : (if ((if b then (1 : UInt64) else 0) == 1) = true then (104 : UInt64) else 100) = if b then 104 else 100 := by
            cases b <;> rfl
          rw [q, q2] at h ⊢
          obtain ⟨r, g1, g2⟩ := t161_sound L hB n f e false b _ a2 (by omega) hb h
          exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp [bpush]⟩
        rw [ite_eq_right (bn h82)] at h ⊢
        rw [ite_eq_right h82]
        by_cases h84 : bget t i = 102
        · have n3 : bget t i ≠ 101 := by rw [h84]; decide
          have n5 : bget t i ≠ 103 := by rw [h84]; decide
          rw [ite_eq_left (bt h84), ite_eq_right (bn n3), ite_eq_right (bn n5)] at h ⊢
          rw [ite_eq_left h84]
          obtain ⟨r, g1, g2⟩ := CP (bpush o 6) (fun l => l) [] (by simp) h
          refine ⟨_, by rw [g1]; rfl, ?_⟩
          rw [g2, (one 102 (by decide) (by decide)).2 h84]; simp [bpush]
        rw [ite_eq_right (bn h84)] at h ⊢
        rw [ite_eq_right h84]
        by_cases h83 : bget t i = 101
        · rw [ite_eq_left (bt h83)] at h ⊢
          rw [ite_eq_left (.inl h83)]
          obtain ⟨r, g1, g2⟩ := CP o (fun l => bpush l 7) [7] (fun _ => rfl) h
          exact ⟨_, by rw [g1]; rfl, g2⟩
        rw [ite_eq_right (bn h83)] at h ⊢
        by_cases h85 : bget t i = 103
        · rw [ite_eq_left (bt h85)] at h ⊢
          rw [ite_eq_left (.inr h85)]
          obtain ⟨r, g1, g2⟩ := CP o (fun l => bpush l 7) [7] (fun _ => rfl) h
          exact ⟨_, by rw [g1]; rfl, g2⟩
        rw [ite_eq_right (bn h85)] at h ⊢
        rw [ite_eq_right (by simp [h83, h85])]
        obtain ⟨r, g1, g2⟩ := CP o (fun l => l) [] (by simp) h
        exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp⟩
    · have hi' : t.length ≤ i.toNat := by have := (not_congr (lt_bsize L)).1 hlt; omega
      rw [ite_eq_right hlt, q_0] at h ⊢
      rw [List.drop_eq_nil_of_le hi']
      cases hcw : (c || w)
      · exact ⟨[], by simp [go, hcw], by simp⟩
      · rw [hcw] at h; simp [bnew] at h

theorem ite_or {α : Type} {c : Prop} [Decidable c] {a b x : α} (h : (if c then a else b) = x) : (c ∧ a = x) ∨ (¬ c ∧ b = x) := by
  by_cases p : c
  · rw [ite_eq_left p] at h; exact .inl ⟨p, h⟩
  · rw [ite_eq_right p] at h; exact .inr ⟨p, h⟩

set_option maxHeartbeats 2000000 in
theorem classes_len : ∀ (f : Nat) (ts : List UInt64) (z z' : UInt64) (r : List UInt64), classes f ts z = some (z', r) → r.length ≤ ts.length
  | 0, _, _, _, _, h => by simp [classes] at h
  | f + 1, [], _, _, _, h => by simp [classes] at h
  | f + 1, k :: l, z, z', r, h => by
    simp only [classes] at h
    split at h
    · split at h
      · have := classes_len f _ _ _ _ h; simp only [List.length_cons]; omega
      · cases h; simp
    · cases h
theorem derive_len {ts r : List UInt64} {z : UInt64} (h : derive ts = some (z, r)) : r.length ≤ ts.length := by
  unfold derive at h; split at h
  · have := classes_len _ _ _ _ _ h; simp only [List.length_cons]; omega
  · cases h; exact Nat.le_refl _

theorem go_len : ∀ (f : Nat) (ts : List UInt64) (c w : Bool) (o : List UInt64), go f ts c w = some o →
    o.length + (if c then 1 else 0) ≤ 10 * ts.length
  | 0, _, _, _, _, h => by simp [go] at h
  | f + 1, ts, c, w, o, h => by
    unfold go at h; dsimp only at h
    by_cases e : ts = []
    · rw [ite_eq_left e] at h
      split at h
      · cases h
      · rename_i cw; cases h
        have : c = false := by cases c <;> simp_all
        subst this; simp
    rw [ite_eq_right e] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have ha : 1 ≤ a.length := splitTok_len hs
    have hl : ts.length = a.length + r.length := by rw [splitTok_app hs, List.length_append]
    dsimp only at h
    by_cases h14 : a.head? = some 14
    · rw [ite_eq_left h14] at h
      -- a name has at least two words
      have h2 : 2 ≤ a.length := by
        cases ts with
        | nil => simp [splitTok] at hs
        | cons k l =>
          have : k = 14 := by simpa [h14] using (splitTok_head hs).symm
          subst this
          simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hs
          obtain ⟨m, r', b1, b2, -⟩ := hs
          cases m with
          | nil => exact absurd rfl (identTok_ne b1)
          | cons _ _ => rw [← b2]; simp
      have tl : (if c then a.tail else if a = OPTW then ON else a).length + (if c then 1 else 0) ≤ a.length := by
        cases c
        · by_cases x : a = OPTW
          · subst x; decide
          · simp [x]
        · simp; omega
      have tl2 : (if c then a.tail else opt a).length + (if c then 1 else 0) ≤ 8 * a.length := by
        cases c
        · simpa using opt_len a h2
        · simp; omega
      split at h
      · rename_i h55
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := go_len f _ _ _ _ h1
        cases r with
        | nil => simp at h55
        | cons k r => simp at this hl ⊢; omega
      · obtain ⟨r', h0, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := go_len f _ _ _ _ h1
        have hr : r'.length ≤ r.length := by
          split at h0
          · obtain ⟨⟨b, r2⟩, h2, rfl⟩ := Option.map_eq_some_iff.1 h0
            have := congrArg List.length (splitTok_app h2); rw [List.length_append] at this; simp only; omega
          · cases h0; exact Nat.le_refl _
        simp only [List.length_append]; simp at this; omega
    rw [ite_eq_right h14] at h
    by_cases cw : (c || w) = true
    · rw [ite_eq_left cw] at h; cases h
    rw [ite_eq_right cw] at h
    have hc : c = false := by
      cases c with
      | false => rfl
      | true => exact absurd rfl cw
    simp only [hc, Bool.false_eq_true, ite_false, Nat.add_zero]
    by_cases h107 : a = [107]
    · rw [ite_eq_left h107] at h
      obtain ⟨⟨n, r1⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      have t1 : (if r1.head? = some 106 then r1.tail else r1).length ≤ r1.length := by split <;> simp
      generalize (if r1.head? = some 106 then r1.tail else r1) = q at h t1
      obtain ⟨⟨v1, v2⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
      have b := bars_len _ _ _ _ hb
      dsimp only at h
      obtain ⟨⟨z, r3⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
      have d3 := derive_len h3
      dsimp only at h
      by_cases hv : n.head? = some 14 ∧ (r3 = [] ∨ DsSpec.first r3 = true) ∧ ¬ drops v2 v1
      · rw [ite_eq_left hv] at h
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := go_len f _ _ _ _ h1
        have n1 := splitTok_len h2
        have := congrArg List.length (splitTok_app h2); rw [List.length_append] at this
        simp only [List.length_append, List.length_cons, List.length_nil, Bool.false_eq_true, ite_false] at *; omega
      · rw [ite_eq_right hv] at h; cases h
    rw [ite_eq_right h107] at h
    rcases ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1; simp only [List.length_append, List.length_cons, List.length_nil, ite_true] at *; omega
    rcases ite_or h with ⟨h3, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1
      have : r.tail.length + 1 = r.length := by
        cases r with
        | nil => cases h3.2
        | cons _ _ => simp
      simp only [List.length_append, List.length_cons, List.length_nil, Bool.false_eq_true, ite_false] at *; omega
    rcases ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h
    rcases ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h
    rcases ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1; have := bool_len (a.headD 0)
      simp only [List.length_append, Bool.false_eq_true, ite_false] at *; omega
    rcases ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1; simp only [List.length_append, List.length_cons, List.length_nil, Bool.false_eq_true, ite_false] at *; omega
    rcases ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1; simp only [List.length_append, List.length_cons, List.length_nil, Bool.false_eq_true, ite_false] at *; omega
    rcases ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1; simp only [List.length_append, List.length_cons, List.length_nil, Bool.false_eq_true, ite_false] at *; omega
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1; simp only [List.length_append, Bool.false_eq_true, ite_false] at *; omega

theorem t332_eq (q : Buf) : t332 q = q ++ BOOL := by simp [t332, t334, t330, bpush, BOOL]
theorem t332_nil : t332 bnew = BOOL := t332_eq bnew
theorem t366_eq : t366 = OPT := by decide

theorem pre_eq {o P Q : Buf} {c : Prop} [Decidable c] (hP : P = Q) (L : o.length < 16777216) : (if c then t6 16777216 o 0 (bsize o) P else o) = if c then Q ++ o else o := by
  split
  · rw [t6_eq _ o _ _ _ L (by rw [bsize_toNat L]; omega) (by simp) (by rw [bsize_toNat L]; simp; omega), hP, bsize_toNat L]; simp [slice]
  · rfl

/-- `Option`, `none` or `some` occurs: `t367` -/
theorem t367_eq {t : Buf} (L : t.length < 16777216) (hB : By t) : ∀ (n f : Nat) (i : UInt64), i.toNat ≤ t.length → t.length - i.toNat < n → t.length - i.toNat < f →
    (t367 n t i == 1) = hasOpt f (t.drop i.toNat)
  | 0, _, _, _, h, _ => by omega
  | n + 1, f, i, hi, hn, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize L).1 hlt
      simp only [t367, ite_eq_left hlt, hasOpt]
      rcases tok0 L hl with ⟨n0, b0⟩ | ⟨n0, a1, a2, a3, a4⟩
      · rw [ite_eq_left (bt n0), b0]; rfl
      · rw [ite_eq_right (bn n0), a3]; dsimp only
        have IH := t367_eq L hB n f _ a2 (by omega) (by omega)
        by_cases k14 : bget t i = 14
        · rw [ite_eq_left (bt k14), t360_eq L hB hl k14 n0]
          by_cases x1 : slice t i.toNat (t0 t i).toNat = OPTW
          · simp [x1]
          by_cases x2 : slice t i.toNat (t0 t i).toNat = NONEW
          · rw [ite_eq_right x1, ite_eq_left x2, ite_eq_right (by decide)]; simp [x2]
          by_cases x3 : slice t i.toNat (t0 t i).toNat = SOMEW
          · rw [ite_eq_right x1, ite_eq_right x2, ite_eq_left x3, ite_eq_right (by decide)]; simp [x3]
          simp only [x1, x2, x3, ite_false, beq_self_eq_true, ite_true, IH]; simp [x1, x2, x3]
        · have ne : ∀ x : List UInt64, x.head? = some 14 → (slice t i.toNat (t0 t i).toNat == x) = false := by
            intro x hx; rw [beq_eq_false_iff_ne]; rintro e; rw [e, hx] at a4; exact k14 (Option.some.inj a4).symm
          rw [ite_eq_right (bn k14), ite_eq_left (by decide), ne OPTW rfl, ne NONEW rfl, ne SOMEW rfl, IH]; rfl
    · have hi' : t.length ≤ i.toNat := by have := (not_congr (lt_bsize L)).1 hlt; omega
      simp only [t367, ite_eq_right hlt, hasOpt]
      rw [List.drop_eq_nil_of_le hi']; rfl

/-- a text that is written after `Q` or as it is: `t162`, `t344` -/
theorem pre_ok {o P Q : Buf} {c : Prop} [Decidable c] (hP : P = Q) (hQ : Q.length < 100) (hl : o.length < 2 ^ 62) (h : (if ((if bsize o < 16777216 then bsize o else 0) == 0) = true then bnew else
      if bsize (if c then t6 16777216 o 0 (bsize o) P else o) < 16777216 then (if c then t6 16777216 o 0 (bsize o) P else o) else bnew) ≠ []) :
    (if ((if bsize o < 16777216 then bsize o else 0) == 0) = true then bnew else
      if bsize (if c then t6 16777216 o 0 (bsize o) P else o) < 16777216 then (if c then t6 16777216 o 0 (bsize o) P else o) else bnew) =
      (if c then Q ++ o else o) ∧ (if c then Q ++ o else o).length < 16777216 ∧ o ≠ [] := by
  have n0 : ¬ ((if bsize o < 16777216 then bsize o else 0) == 0) = true := fun e => by rw [ite_eq_left e] at h; exact h rfl
  have L : o.length < 16777216 := by
    by_cases b : bsize o < 16777216
    · rw [UInt64.lt_iff_toNat_lt] at b; simp [bsize] at b; omega
    · rw [ite_eq_right b] at n0; exact absurd rfl n0
  rw [ite_eq_right n0] at h ⊢
  have e : (if c then t6 16777216 o 0 (bsize o) P else o) = if c then Q ++ o else o := by
    split
    · rw [t6_eq _ o _ _ _ L (by rw [bsize_toNat L]; omega) (by simp) (by rw [bsize_toNat L]; simp; omega), hP, bsize_toNat L]; simp [slice]
    · rfl
  rw [e] at h ⊢
  have b : bsize (if c then Q ++ o else o) < 16777216 := by
    apply Classical.byContradiction; intro b; rw [ite_eq_right b] at h; exact h rfl
  rw [ite_eq_left b]
  refine ⟨rfl, ?_, fun e => n0 (by subst e; rfl)⟩
  have : (if c then Q ++ o else o).length < 2 ^ 63 := by
    split
    · rw [List.length_append]; omega
    · omega
  rw [UInt64.lt_iff_toNat_lt] at b; simp [bsize] at b; omega


/-! ### the pattern `⟨ a , b ⟩` -/
theorem t17_conv {t : Buf} (L : t.length < 16777216) : ∀ (n : Nat) (a e b : UInt64), e.toNat - a.toNat < n → a.toNat ≤ e.toNat → e.toNat ≤ t.length →
    slice t b.toNat (b.toNat + (e.toNat - a.toNat)) = slice t a.toNat e.toNat → t17 n t a e b = 1
  | 0, _, _, _, h, _, _, _ => by omega
  | n + 1, a, e, b, h, h1, h2, h3 => by
    simp only [t17]
    by_cases hl : a.toNat < e.toNat
    · have ln := congrArg List.length h3
      rw [slice_len h1 h2] at ln
      have hb : b.toNat + (e.toNat - a.toNat) ≤ t.length := by unfold slice at ln; simp at ln; omega
      have s1 := slice_cons hl h2
      have s2 : slice t b.toNat (b.toNat + (e.toNat - a.toNat)) = t.getD b.toNat 0 :: slice t (b.toNat + 1) (b.toNat + (e.toNat - a.toNat)) := slice_cons (by omega) hb
      rw [s1, s2] at h3; injection h3 with h3 h4
      have a1 : (a + 1).toNat = a.toNat + 1 := add1 (by omega)
      have b1 : (b + 1).toNat = b.toNat + 1 := add1 (by omega)
      rw [ite_eq_left (UInt64.lt_iff_toNat_lt.2 hl), ite_eq_left ((lt_bsize L).2 (by omega)), ite_eq_left (by rw [BufL.bget_eq_getD, BufL.bget_eq_getD, h3]; simp)]
      exact t17_conv L n (a + 1) e (b + 1) (by omega) (by omega) h2 (by rw [a1, b1, show b.toNat + 1 + (e.toNat - (a.toNat + 1)) = b.toNat + (e.toNat - a.toNat) by omega]; exact h4)
    · rw [ite_eq_right (fun h => hl (UInt64.lt_iff_toNat_lt.1 h))]

/-- the tokens `xs`, a `,` after each, from `s` to `i` -/
def Ch (t : Buf) (i : UInt64) : UInt64 → List (List UInt64) → Prop
  | s, [] => s = i
  | s, x :: xs => s.toNat < (t0 t s).toNat ∧ (t0 t s).toNat < i.toNat ∧ i.toNat ≤ t.length ∧ slice t s.toNat (t0 t s).toNat = x ∧ Ch t i (t0 t s + 1) xs
theorem Ch.le {t : Buf} {i : UInt64} (hi : i.toNat < 16777216) : ∀ {xs : List (List UInt64)} {s : UInt64}, Ch t i s xs → s.toNat ≤ i.toNat
  | [], _, h => by rw [show _ = _ from h]; exact Nat.le_refl _
  | _ :: _, _, h => by have := h.1; have := h.2.1; omega
theorem Ch.snoc {t : Buf} (L : t.length < 16777216) {i : UInt64} (h1 : i.toNat < (t0 t i).toNat) (h2 : (t0 t i).toNat < t.length) : ∀ {xs : List (List UInt64)} {s : UInt64}, Ch t i s xs →
    Ch t (t0 t i + 1) s (xs ++ [slice t i.toNat (t0 t i).toNat])
  | [], s, h => by
    have : s = i := h; subst this
    have : (t0 t s + 1).toNat = (t0 t s).toNat + 1 := add1 (by omega)
    exact ⟨h1, by omega, by omega, rfl, rfl⟩
  | x :: xs, s, h => by
    have : (t0 t i + 1).toNat = (t0 t i).toNat + 1 := add1 (by omega)
    obtain ⟨g1, g2, g3, g4, g5⟩ := h
    exact ⟨g1, by omega, by omega, g4, Ch.snoc L h1 h2 g5⟩
theorem t274_ok {t : Buf} (L : t.length < 16777216) {i : UInt64} (h1 : i.toNat < (t0 t i).toNat) (h2 : (t0 t i).toNat ≤ t.length) (hw : slice t i.toNat (t0 t i).toNat ≠ WILD) :
    ∀ (n : Nat) (xs : List (List UInt64)) (s : UInt64), i.toNat - s.toNat < n → Ch t i s xs → t274 n t s i = 0 → slice t i.toNat (t0 t i).toNat ∉ xs
  | 0, _, _, h, _, _ => by omega
  | n + 1, [], _, _, _, _ => by simp
  | n + 1, x :: xs, s, hn, hc, h => by
    obtain ⟨g1, g2, g3, g4, g5⟩ := hc
    have e1 : (t0 t s + 1).toNat = (t0 t s).toNat + 1 := add1 (by omega)
    simp only [t274] at h
    rw [ite_eq_left (UInt64.lt_iff_toNat_lt.2 (by omega))] at h
    have t4z : t4 t i (t0 t i) = 0 := by rw [t4_eq t i _ L h1 h2, ite_eq_right hw]
    split at h
    · rw [t4z] at h; exact absurd h (by decide)
    · rename_i hne
      intro hm; rcases List.mem_cons.1 hm with e | hm
      · refine hne (bt (t17_conv L 16777216 s (t0 t s) i (by omega) (by omega) (by omega) ?_))
        have l1 := slice_len (t := t) (Nat.le_of_lt h1) h2
        have l2 := slice_len (t := t) (Nat.le_of_lt g1) (by omega)
        rw [e, ← g4, l2] at l1
        rw [show i.toNat + ((t0 t s).toNat - s.toNat) = (t0 t i).toNat by omega, e, g4]
      · exact t274_ok L h1 h2 hw n xs (t0 t s + 1) (by omega) g5 h hm

theorem pk7 (o : Buf) : t260 7 19281113214360585 o = o ++ [9, 14, 1, 64, 1, 36, 1] := by simp [t260, bpush]; decide
theorem pk4 (o : Buf) : t260 4 1744848897 o = o ++ [1, 36, 0, 13] := by simp [t260, bpush]; decide
theorem pk6 (o : Buf) : t260 6 1266714704878610 o = o ++ [18, 14, 1, 64, 1, 36] := by simp [t260, bpush]; decide
theorem w15 : (15 : UInt64) ≠ 0 := by decide
theorem nz {q : UInt64} : ¬ ((0 : UInt64) == (if (q == 15) = true then q else 19)) = true := by
  simp only [beq_iff_eq]; split
  · rename_i h; rw [h]; decide
  · decide

theorem t275_ok {t : Buf} (L : t.length < 16777216) {s : UInt64} : ∀ (n f : Nat) (i k : UInt64) (o : Buf) (xs : List (List UInt64)), t.length - i.toNat < f →
    k.toNat < 20 → i.toNat ≤ t.length → Ch t i s xs → (t275 n t s i k o).1 ≠ 0 →
    ∃ w, pat f k.toNat xs (t.drop i.toNat) = some (w, t.drop (t275 n t s i k o).1.toNat) ∧ (t275 n t s i k o).2 = o ++ w ∧ i.toNat < (t275 n t s i k o).1.toNat ∧
      (t275 n t s i k o).1.toNat ≤ t.length
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [t275] at h
  | _ + 1, 0, _, _, _, _, h, _, _, _, _ => by omega
  | n + 1, f + 1, i, k, o, xs, h1, hk, hi, hc, h => by
    simp only [t275] at h ⊢
    by_cases hz : ((if (bget t i == 14) = true then if (t0 t i == 0) = true then (0 : UInt64) else if k < 10 then if (t274 16777216 t s i ||| t125 t i == 0) = true then
        (if (bget t (t0 t i) == 15) = true then bget t (t0 t i) else if (bget t (t0 t i) == 103) = true then bget t (t0 t i + 1) else 0) else 0 else 0 else 0) ==
        (if (bget t (t0 t i) == 15) = true then bget t (t0 t i) else 19)) = true
    · rw [ite_eq_left hz] at h
      rw [ite_eq_left hz]
      have h14 : bget t i = 14 := by
        apply Classical.byContradiction; intro hn; rw [ite_eq_right (bn hn)] at hz; exact nz hz
      have hl := pos_lt (by rw [h14]; exact w14)
      rw [ite_eq_left (bt h14)] at hz
      have h0 : t0 t i ≠ 0 := by
        intro hn; rw [ite_eq_left (bt hn)] at hz; exact nz hz
      rw [ite_eq_right (bn h0)] at hz
      have k9 : k < 10 := by
        apply Classical.byContradiction; intro hn; rw [ite_eq_right hn] at hz; exact nz hz
      rw [ite_eq_left k9] at hz
      have hd' : t274 16777216 t s i ||| t125 t i = 0 := by
        apply Classical.byContradiction; intro hn; rw [ite_eq_right (bn hn)] at hz; exact nz hz
      rw [ite_eq_left (bt hd')] at hz
      obtain ⟨hd, hd2⟩ := UInt64.or_eq_zero_iff.1 hd'
      rcases tok0 L hl with ⟨h0', -⟩ | ⟨-, a1, a2, a3, a4⟩
      · exact absurd h0' h0
      have hnd : ¬ ((slice t i.toNat (t0 t i).toNat).head? ≠ some 14 ∨ 9 < k.toNat ∨ (slice t i.toNat (t0 t i).toNat ≠ WILD ∧ slice t i.toNat (t0 t i).toNat ∈ xs) ∨ slice t i.toNat (t0 t i).toNat ∈ FunSpec.ctors) := by
        have := UInt64.lt_iff_toNat_lt.1 k9; simp only [UInt64.reduceToNat] at this
        rw [a4, h14]
        rintro (h | h | ⟨h, h'⟩ | h)
        · exact h rfl
        · omega
        · exact t274_ok L a1 a2 h 16777216 xs s (by omega) hc hd h'
        · exact FunSpec.t125_sound t i _ _ L hl (slice_app (Nat.le_of_lt a1)) (by rw [hd2]; decide) h
      simp only [pat, a3, Option.bind_some, hnd, ite_false]
      have k1 : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have kk : UInt64.ofNat k.toNat = k := by simp
      by_cases h15 : bget t (t0 t i) = 15
      · have jl := pos_lt (by rw [h15]; exact w15)
        have j1 : (t0 t i + 1).toNat = (t0 t i).toNat + 1 := add1 (by omega)
        have dj : t.drop (t0 t i).toNat = 15 :: t.drop (t0 t i + 1).toNat := by rw [drop_cons' jl, ← BufL.bget_eq_getD, h15, j1]
        rw [ite_eq_left (bt h15)] at h ⊢
        obtain ⟨w, g1, g2, g3, g4⟩ := t275_ok L n f (t0 t i + 1) (k + 1) _ (xs ++ [slice t i.toNat (t0 t i).toNat]) (by omega) (by omega) (by omega) (hc.snoc L a1 jl) h
        rw [k1] at g1
        simp only [dj, g1, Option.map_some]
        refine ⟨_, rfl, ?_, by omega, g4⟩
        rw [g2, pk7, t6_eq _ t _ _ _ L a2 (by omega) (by omega)]
        simp [plet, PV, bpush, kk]
      · simp only [beq_iff_eq, h15, ite_false] at hz
        have h85 : bget t (t0 t i) = 103 := by
          apply Classical.byContradiction; intro hn; rw [ite_eq_right hn] at hz; exact absurd hz (by decide)
        rw [ite_eq_left h85] at hz
        have jl := pos_lt (by rw [h85]; decide)
        have j1 : (t0 t i + 1).toNat = (t0 t i).toNat + 1 := add1 (by omega)
        have jl2 := pos_lt (by rw [hz]; decide)
        have j2 : (t0 t i + 2).toNat = (t0 t i).toNat + 2 := addU (by omega) (by decide)
        have dj : t.drop (t0 t i).toNat = 103 :: 19 :: t.drop (t0 t i + 2).toNat := by
          rw [drop_cons' jl, ← BufL.bget_eq_getD, h85, ← j1, drop_cons' jl2, ← BufL.bget_eq_getD, hz, j1, j2]
        rw [ite_eq_right (bn h15)] at h ⊢
        simp only [dj]
        refine ⟨_, rfl, ?_, by simp only [j2]; omega, by simp only [j2]; omega⟩
        rw [pk7, pk4, t6_eq _ t _ _ _ L a2 (by omega) (by omega)]
        simp [plet, PV, bpush, kk]
    · rw [ite_eq_right hz] at h; exact absurd rfl h

/-- the seven high bytes of a number are 0 -/
theorem hi0 {a b c d e f g : UInt64} : a ||| b ||| c ||| d ||| e ||| f ||| g = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 := by
  simp only [UInt64.or_eq_zero_iff, and_assoc]
theorem t163_sound {t : Buf} (L : t.length < 16777216) : ∀ (n f : Nat) (i : UInt64) (o : Buf), i.toNat ≤ t.length → t.length - i.toNat < f →
    t163 n t i o ≠ [] → ∃ r, dig f (t.drop i.toNat) = some r ∧ t163 n t i o = o ++ r
  | 0, _, _, _, _, _, h => by simp [t163, bnew] at h
  | _ + 1, 0, _, _, _, h, _ => by omega
  | n + 1, f + 1, i, o, hi, h1, h => by
    have nb : ¬ (bnew ≠ []) := by simp [bnew]
    simp only [t163] at h ⊢
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize L).1 hlt
      rw [ite_eq_left hlt] at h ⊢
      have hne : t.drop i.toNat ≠ [] := by intro e; have := congrArg List.length e; simp at this; omega
      rcases tok0 L hl with ⟨h0, a⟩ | ⟨h0, a1, a2, a3, a4⟩
      · rw [ite_eq_left (bt h0)] at h; exact absurd h nb
      rw [ite_eq_right (bn h0)] at h ⊢
      simp only [dig, hne, ite_false, a3, Option.bind_some, headDrop (show (5 : UInt64) ≠ 0 by decide)]
      by_cases h5 : bget t i = 55 ∧ bget t (t0 t i) = 5
      · obtain ⟨h55, h5⟩ := h5
        have e1 : t0 t i = i + 1 := by simp [t0, h55]
        have i1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
        have one : slice t i.toNat (t0 t i).toNat = [55] := by
          rw [drop_cons' hl, ← BufL.bget_eq_getD, h55] at a3
          simp only [splitTok, show ¬ ((55 : UInt64) = 5) by decide, show ¬ ((55 : UInt64) = 14) by decide, ite_false, Option.some.injEq, Prod.mk.injEq] at a3
          exact a3.1.symm
        have gd : ∀ k : UInt64, k.toNat < 20 → bget t (t0 t i + k) = (t.drop (t0 t i).toNat).getD k.toNat 0 := fun k hk => by
          rw [BufL.bget_eq_getD, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
        have c5 : (if (bget t i == 55) = true then bget t (t0 t i) else 0) = 5 := by simp [h55, h5]
        rw [ite_eq_left (bt c5)] at h ⊢
        rw [ite_eq_left ⟨one, h5⟩]
        simp only [gd 1 (by decide), gd 2 (by decide), gd 3 (by decide), gd 4 (by decide), gd 5 (by decide), gd 6 (by decide), gd 7 (by decide), gd 8 (by decide)] at h ⊢
        have ln := t.length_drop (i := (t0 t i).toNat)
        have dd : (t.drop (t0 t i).toNat).drop 9 = t.drop ((t0 t i).toNat + 9) := by rw [List.drop_drop]
        rw [dd]
        generalize hr : t.drop (t0 t i).toNat = r at *
        by_cases big : 9 ≤ r.length
        · have z : ¬ (t0 t (t0 t i) == 0) = true := by
            have T : ∀ e, bget t e = 5 → t0 t e = if e + 8 < bsize t then e + 9 else 0 := fun e h => by simp [t0, h]
            rw [T _ h5, ite_eq_left]
            · simp only [beq_iff_eq]; intro hh; have := congrArg UInt64.toNat hh; rw [UInt64.toNat_add] at this; simp at this; omega
            · refine (lt_bsize L).2 ?_; rw [UInt64.toNat_add]; simp; omega
          simp only [z, Bool.false_eq_true, ite_false] at h ⊢
          obtain ⟨x0, b, x2, x3, x4, x5, x6, x7, x8, r', rfl⟩ : ∃ x0 b x2 x3 x4 x5 x6 x7 x8 r', r = x0 :: b :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: r' := by
            match r, big with
            | x0 :: b :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: r', _ => exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
          simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
            List.cons.injEq, and_true] at h ⊢
          have B : (if (b == 0) = true then (1 : UInt64) else if b < 10 then x2 ||| x3 ||| x4 ||| x5 ||| x6 ||| x7 ||| x8 else 1) = 0 ↔
              1 ≤ b ∧ b ≤ 9 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 ∧ x8 = 0 := by
            have p : (b = 0) ↔ ¬ 1 ≤ b := by rw [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]; simp only [UInt64.reduceToNat]; omega
            have q : b < 10 ↔ b ≤ 9 := by rw [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]; simp only [UInt64.reduceToNat]; omega
            by_cases b0 : b = 0
            · have := p.1 b0; simp [b0]
            · have p1 : 1 ≤ b := Classical.byContradiction fun h => b0 (p.2 h)
              simp only [beq_iff_eq, b0, ite_false, p1, true_and, ← q]
              by_cases b9 : b < 10
              · simp only [b9, ite_true, true_and, hi0]
              · simp [b9]
          by_cases hb : 1 ≤ b ∧ b ≤ 9 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 ∧ x8 = 0
          · rw [ite_eq_left (bt (B.2 hb))] at h ⊢
            rw [ite_eq_left hb]
            have e9 : (t0 t i + 9).toNat = (t0 t i).toNat + 9 := by rw [UInt64.toNat_add]; simp; simp at ln; omega
            obtain ⟨r2, g1, g2⟩ := t163_sound L n f (t0 t i + 9) _ (by rw [e9]; simp at ln; omega) (by rw [e9]; omega) h
            rw [e9] at g1
            exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp [bpush]⟩
          · rw [ite_eq_right (fun e => hb (B.1 (by simpa using e)))] at h; exact absurd h nb
        · -- a number has nine words
          have z : t0 t (t0 t i) = 0 := by
            have T : ∀ e, bget t e = 5 → t0 t e = if e + 8 < bsize t then e + 9 else 0 := fun e h => by simp [t0, h]
            rw [T _ h5, ite_eq_right]
            intro hh; have := (lt_bsize L).1 hh; rw [UInt64.toNat_add] at this; simp at this; omega
          rw [z] at h; exact absurd h (by simp [bnew])
      have c5 : ¬ ((if (bget t i == 55) = true then bget t (t0 t i) else 0) == 5) = true := by
        simp only [beq_iff_eq]; split
        · rename_i h; exact fun e => h5 ⟨h, e⟩
        · decide
      have n55 : ¬ (slice t i.toNat (t0 t i).toNat = [55] ∧ bget t (t0 t i) = 5) := by
        rintro ⟨e, e5⟩; rw [e] at a4; simp at a4; exact h5 ⟨a4.symm, e5⟩
      rw [ite_eq_right c5] at h ⊢
      rw [ite_eq_right n55]
      simp only [headDrop (show (102 : UInt64) ≠ 0 by decide)]
      by_cases h8 : bget t i = 18 ∧ bget t (t0 t i) = 102
      · obtain ⟨h18, h84⟩ := h8
        have one : slice t i.toNat (t0 t i).toNat = [18] := by
          rw [drop_cons' hl, ← BufL.bget_eq_getD, h18] at a3
          simp only [splitTok, show ¬ ((18 : UInt64) = 5) by decide, show ¬ ((18 : UInt64) = 14) by decide, ite_false, Option.some.injEq, Prod.mk.injEq] at a3
          exact a3.1.symm
        have jl := pos_lt (show bget t (t0 t i) ≠ 0 by rw [h84]; decide)
        have j1 : (t0 t i + 1).toNat = (t0 t i).toNat + 1 := add1 (by omega)
        have c8 : ((if (bget t i == 18) = true then bget t (t0 t i) else 0) == 102) = true := by simp [h18, h84]
        rw [ite_eq_left c8] at h ⊢
        rw [ite_eq_left ⟨one, h84⟩, List.tail_drop, ← j1]
        have T := t275_ok L (s := t0 t i + 1) 16777216 ((t.drop (t0 t i).toNat).length + 1) (t0 t i + 1) 1 (bpush (bpush (t260 6 1266714704878610 o) 0) 19) [] (by rw [List.length_drop]; omega) (by decide)
          (by omega) rfl
        generalize t275 16777216 t (t0 t i + 1) (t0 t i + 1) 1 (bpush (bpush (t260 6 1266714704878610 o) 0) 19) = v at T h ⊢
        obtain ⟨p, o1⟩ := v
        simp only at T h ⊢
        by_cases z : p = 0
        · rw [ite_eq_left (bt z)] at h; exact absurd h nb
        rw [ite_eq_right (bn z)] at h ⊢
        obtain ⟨w, g1, g2, g3, g4⟩ := T z
        simp only [UInt64.reduceToNat] at g1
        rw [g1, Option.bind_some]
        rw [g2, pk6] at h ⊢
        obtain ⟨r, g5, g6⟩ := t163_sound L n f _ _ g4 (by omega) h
        exact ⟨_, by rw [g5]; rfl, by rw [g6]; simp [bpush, PV]⟩
      have c8 : ¬ ((if (bget t i == 18) = true then bget t (t0 t i) else 0) == 102) = true := by
        simp only [beq_iff_eq]; split
        · rename_i h; exact fun e => h8 ⟨h, e⟩
        · decide
      have n8 : ¬ (slice t i.toNat (t0 t i).toNat = [18] ∧ bget t (t0 t i) = 102) := by
        rintro ⟨e, e5⟩; rw [e] at a4; simp at a4; exact h8 ⟨a4.symm, e5⟩
      rw [ite_eq_right c8, t6_eq _ t _ _ _ L a2 (by omega) (by omega)] at h ⊢
      rw [ite_eq_right n8]
      obtain ⟨r, g1, g2⟩ := t163_sound L n f (t0 t i) _ a2 (by omega) h
      exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp⟩
    · have hi' : t.length ≤ i.toNat := by have := (not_congr (lt_bsize L)).1 hlt; omega
      rw [ite_eq_right hlt] at h ⊢
      rw [List.drop_eq_nil_of_le hi']
      exact ⟨[], by simp [dig], by simp⟩

theorem pat_len : ∀ (f k : Nat) (xs : List (List UInt64)) (ts w r : List UInt64), pat f k xs ts = some (w, r) → w.length + 8 * r.length ≤ 8 * ts.length
  | 0, _, _, _, _, _, h => by simp [pat] at h
  | f + 1, k, xs, ts, w, r, h => by
    simp only [pat] at h
    obtain ⟨⟨x, r0⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have hl : ts.length = x.length + r0.length := by rw [splitTok_app hs, List.length_append]
    have hx := splitTok_len hs
    dsimp only at h; split at h
    · cases h
    split at h
    · obtain ⟨⟨w', r2⟩, h1, h⟩ := Option.map_eq_some_iff.1 h
      have := pat_len f _ _ _ _ _ h1
      cases h; simp [plet, PV] at hl hx ⊢; omega
    · cases h; simp [plet, PV] at hl hx ⊢; omega
    · cases h
theorem dig_len : ∀ (f : Nat) (ts o : List UInt64), dig f ts = some o → o.length ≤ 8 * ts.length
  | 0, _, _, h => by simp [dig] at h
  | f + 1, ts, o, h => by
    simp only [dig] at h
    split at h
    · cases h; simp
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have hl : ts.length = a.length + r.length := by rw [splitTok_app hs, List.length_append]
    dsimp only at h
    split at h
    · rename_i hc
      split at h
      · rename_i hb
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := dig_len f _ _ h1
        have h7 := congrArg List.length hb.2.2
        rw [hc.1] at hl; simp at this h7 hl ⊢; omega
      · cases h
    split at h
    · rename_i hc
      obtain ⟨⟨w, r1⟩, h0, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      dsimp only at h1
      have := dig_len f _ _ h1
      have p := pat_len _ _ _ _ _ _ h0
      have : 1 ≤ r.length := by cases r <;> simp at hc ⊢
      rw [hc.1] at hl; simp [PV] at this hl p ⊢; omega
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := dig_len f _ _ h1; rw [List.length_append]; omega

/-- bytes stay bytes -/
theorem pat_by : ∀ (f k : Nat) (xs : List (List UInt64)) (ts w r : List UInt64), By ts → pat f k xs ts = some (w, r) → By w ∧ By r
  | 0, _, _, _, _, _, _, h => by simp [pat] at h
  | f + 1, k, xs, ts, w, r, hB, h => by
    simp only [pat] at h
    obtain ⟨⟨x, r0⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    rw [splitTok_app hs] at hB
    have hx : By x := fun c hc => hB c (List.mem_append_left _ hc)
    have hr : By r0 := fun c hc => hB c (List.mem_append_right _ hc)
    dsimp only at h; split at h
    · cases h
    rename_i hn
    have hk : k ≤ 9 := by omega
    have hp : ∀ l, By (plet k l x) := by
      intro l c hc
      have hd : (48 + UInt64.ofNat k).toNat < 256 := by rw [UInt64.toNat_add]; simp; omega
      simp only [plet, PV, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (((((rfl | hc) | rfl) | hc) | hc) | hc) | hc
      · decide
      · exact hx c hc
      · decide
      · rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
      · rcases hc with rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · exact hd
      · cases l <;> simp at hc; rcases hc with rfl | rfl <;> decide
      · rcases hc with rfl | rfl <;> decide
    split at h
    · obtain ⟨⟨w', r2⟩, h1, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      obtain ⟨i1, i2⟩ := pat_by f _ _ _ _ _ (fun c hc => hr c (List.mem_cons_of_mem _ hc)) h1
      exact ⟨fun c hc => (List.mem_append.1 hc).elim (hp false c) (i1 c), i2⟩
    · cases h; exact ⟨hp true, fun c hc => hr c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))⟩
    · cases h
theorem dig_by : ∀ (f : Nat) (ts o : List UInt64), By ts → dig f ts = some o → By o
  | 0, _, _, _, h => by simp [dig] at h
  | f + 1, ts, o, hB, h => by
    simp only [dig] at h
    split at h
    · cases h; intro c hc; cases hc
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    rw [splitTok_app hs] at hB
    have ha : By a := fun c hc => hB c (List.mem_append_left _ hc)
    have hr : By r := fun c hc => hB c (List.mem_append_right _ hc)
    dsimp only at h
    split at h
    · split at h
      · rename_i hb
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have I := dig_by f _ _ (fun c hc => hr c (List.mem_of_mem_drop hc)) h1
        have b9 := UInt64.le_iff_toNat_le.1 hb.2.1
        have hd : (48 + r.getD 1 0).toNat < 256 := by rw [UInt64.toNat_add]; simp at b9 ⊢; omega
        intro c hc; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with (rfl | rfl | rfl | rfl | rfl) | hc
        · decide
        · decide
        · decide
        · exact hd
        · decide
        · exact I c hc
      · cases h
    split at h
    · obtain ⟨⟨w, r1⟩, h0, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨i1, i2⟩ := pat_by _ _ _ _ _ _ (fun c hc => hr c (List.mem_of_mem_tail hc)) h0
      have I := dig_by f _ _ i2 h1
      intro c hc; simp only [PV, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (((rfl | hc) | hc) | hc) | hc
      · decide
      · rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
      · rcases hc with rfl | rfl <;> decide
      · exact i1 c hc
      · exact I c hc
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact fun c hc => (List.mem_append.1 hc).elim (ha c) (dig_by f _ _ hr h1 c)

/-- **the stage meets its specification** -/
theorem t162_sound (t : Buf) (L : t.length < 16777216) (hB : By t) (h : t162 t ≠ []) : dots t = some (t162 t) ∧ (t162 t).length < 16777216 := by
  unfold t162 at h ⊢; simp only at h ⊢
  have hd : t163 16777216 t 0 bnew ≠ [] := by
    intro e; rw [e] at h; exact h (by decide)
  obtain ⟨t', d1, d2⟩ := t163_sound L 16777216 (t.length + 1) 0 bnew (by simp) (by simp) hd
  have d2 : t163 16777216 t 0 bnew = t' := by simpa [bnew] using d2
  simp only [UInt64.toNat_zero, List.drop_zero] at d1
  rw [d2] at h ⊢
  have hs' : bsize t' < 16777216 := by
    apply Classical.byContradiction; intro hs'; rw [ite_eq_right hs'] at h; exact h rfl
  have L' : t'.length < 16777216 := by
    have := dig_len _ _ _ d1
    rw [UInt64.lt_iff_toNat_lt] at hs'; simp [bsize] at hs'; omega
  have B' : By t' := dig_by _ _ _ hB d1
  rw [ite_eq_left hs'] at h ⊢
  have hb := t333_eq (a := 110) (b := 114) (l := 111) (u := 113) (btw rfl rfl) L' 16777216 (t'.length + 1) 0 (by simp) (by simpa using L') (by simp)
  have hq := t367_eq L' B' 16777216 (t'.length + 1) 0 (by simp) (by simpa using L') (by simp)
  simp only [UInt64.toNat_zero, List.drop_zero] at hb hq
  have hc : ((if (t367 16777216 t' 0 == 1) = true then 1 else t333 16777216 t' 0 110 114) == 1) = (hasOpt (t'.length + 1) t' || hasBool (t'.length + 1) t') := by
    rw [hq]; cases hasOpt (t'.length + 1) t'
    · simpa using hb
    · rfl
  have hP : t332 (if (t367 16777216 t' 0 == 1) = true then t366 else bnew) = (if hasOpt (t'.length + 1) t' = true then OPT else []) ++ BOOL := by
    rw [hq, t332_eq, t366_eq]; rfl
  have hv : ∀ o : List UInt64, (if (hasOpt (t'.length + 1) t' || hasBool (t'.length + 1) t') = true then ((if hasOpt (t'.length + 1) t' = true then OPT else []) ++ BOOL) ++ o else o) =
      if hasOpt (t'.length + 1) t' then OPT ++ BOOL ++ o else if hasBool (t'.length + 1) t' then BOOL ++ o else o := by
    intro o; cases hasOpt (t'.length + 1) t' <;> cases hasBool (t'.length + 1) t' <;> simp
  have hQ : ((if hasOpt (t'.length + 1) t' = true then OPT else []) ++ BOOL).length < 100 := by split <;> decide
  rw [hc] at h ⊢
  generalize hPP : t332 (if (t367 16777216 t' 0 == 1) = true then t366 else bnew) = PP at hP h ⊢
  generalize hP2 : (if (hasOpt (t'.length + 1) t' || hasBool (t'.length + 1) t') = true then t6 16777216 (t161 16777216 t' 0 0 bnew) 0 (bsize (t161 16777216 t' 0 0 bnew)) PP else t161 16777216 t' 0 0 bnew) = p at h ⊢
  have nx : ¬ ((if (t333 16777216 p 0 117 119 == 1) = true then (if (t333 16777216 p 0 78 80 == 1) = true then k1 else t333 16777216 p 0 82 84) else 0) == 1) = true := by
    intro e; rw [ite_eq_left e] at h; revert h; split <;> (try split) <;> simp [bnew]
  rw [ite_eq_right nx] at h ⊢
  subst hP2
  have h0 : t161 16777216 t' 0 0 bnew ≠ [] := by
    intro e; rw [e] at h; exact h rfl
  obtain ⟨r, g1, g2⟩ := t161_sound L' B' 16777216 (t'.length + 1) 0 false false bnew (by simp) (by simp) (fun h => by cases h) h0
  have g2 : t161 16777216 t' 0 0 bnew = r := by simpa [bnew] using g2
  have hl := go_len _ _ _ _ _ g1; simp at hl
  rw [g2] at h nx ⊢
  obtain ⟨a1, a2, -⟩ := pre_ok hP hQ (by omega) h
  simp only [UInt64.toNat_zero, List.drop_zero] at g1
  rw [a1]
  have lr : r.length < 16777216 := by
    split at a2
    · rw [List.length_append] at a2; omega
    · exact a2
  have eP := pre_eq (o := r) (c := (hasOpt (t'.length + 1) t' || hasBool (t'.length + 1) t') = true) hP lr
  rw [eP] at nx
  refine ⟨?_, a2⟩
  unfold dots
  rw [d1, Option.bind_some, g1, Option.bind_some]
  dsimp only
  rw [← hv r]
  generalize (if (hasOpt (t'.length + 1) t' || hasBool (t'.length + 1) t') = true then ((if hasOpt (t'.length + 1) t' = true then OPT else []) ++ BOOL) ++ r else r) = v at a2 nx ⊢
  have hx := fun a b l u (ab : ∀ k : UInt64, (a < k ∧ k < b) ↔ (l ≤ k ∧ k ≤ u)) => t333_eq (a := a) (b := b) (l := l) (u := u) ab a2 16777216 (v.length + 1) 0 (by simp) (by simpa using a2) (by simp)
  simp only [UInt64.toNat_zero, List.drop_zero] at hx
  rw [ite_eq_left]
  refine ⟨a2, ?_⟩
  rw [← hx 117 119 118 118 (btw rfl rfl), ← hx 78 80 79 79 (btw rfl rfl), ← hx 82 84 83 83 (btw rfl rfl)]
  rintro ⟨e1, e2 | e2⟩ <;> apply nx <;> rw [ite_eq_left e1]
  · rw [ite_eq_left e2]; rfl
  · split
    · rfl
    · exact e2

/-! ## a text without dots and new words -/
/-- no `.` token, no word over 98, no `Option`, `none`, `some` -/
def plain : Nat → List UInt64 → Bool
  | 0, _ => false
  | f + 1, ts => match splitTok ts with
    | none => ts.isEmpty
    | some (a, r) => a.headD 0 != 55 && decide (a.headD 0 ≤ 98) && !(a == OPTW || a == NONEW || a == SOMEW) && plain f r

theorem t351_ok {t : Buf} (L : t.length < 16777216) (hB : By t) : ∀ (n f : Nat) (i : UInt64), i.toNat ≤ t.length → t.length - i.toNat < f → t351 n t i = 1 → plain f (t.drop i.toNat) = true
  | 0, _, _, _, _, h => by simp [t351] at h
  | _ + 1, 0, _, _, h, _ => by omega
  | n + 1, f + 1, i, hi, h1, h => by
    simp only [t351] at h
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize L).1 hlt
      rw [ite_eq_left hlt] at h
      split at h
      · exact absurd h (by decide)
      rename_i k55
      split at h
      · exact absurd h (by decide)
      rename_i k98
      rcases tok0 L hl with ⟨n0, -⟩ | ⟨n0, a1, a2, a3, a4⟩
      · rw [ite_eq_left (bt n0)] at h; exact absurd h (by decide)
      rw [ite_eq_right (bn n0)] at h
      have hk : (slice t i.toNat (t0 t i).toNat).headD 0 = bget t i := by rw [List.headD_eq_head?_getD, a4]; rfl
      rcases ite_or h with ⟨x, h⟩ | ⟨-, h⟩
      case inr => exact absurd h (by decide)
      have no : slice t i.toNat (t0 t i).toNat ≠ OPTW ∧ slice t i.toNat (t0 t i).toNat ≠ NONEW ∧ slice t i.toNat (t0 t i).toNat ≠ SOMEW := by
        by_cases k14 : bget t i = 14
        · rw [ite_eq_left (bt k14), t360_eq L hB hl k14 n0] at x
          refine ⟨?_, ?_, ?_⟩ <;> intro e <;> rw [e] at x <;> exact absurd x (by decide)
        · refine ⟨?_, ?_, ?_⟩ <;> intro e <;> rw [e] at a4 <;> exact k14 (Option.some.inj a4).symm
      simp only [plain, a3, hk, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, no.1, no.2.1, no.2.2, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, not_false_eq_true, and_true]
      exact ⟨⟨fun e => k55 (bt e), UInt64.not_lt.1 k98⟩, t351_ok L hB n f _ a2 (by omega) h⟩
    · have e : t.drop i.toNat = [] := List.drop_eq_nil_of_le (by have := mt (lt_bsize L).2 hlt; omega)
      rw [e]; rfl

theorem plain_hd {f : Nat} {ts : List UInt64} (h : plain f ts = true) {k : UInt64} (hk : k = 55 ∨ 98 < k) : ts.head? ≠ some k := by
  intro e
  cases f with
  | zero => cases h
  | succ f =>
    simp only [plain] at h
    split at h
    · cases ts with
      | nil => cases e
      | cons => cases h
    · rename_i a r hs
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
      have e2 := splitTok_app hs; have l := splitTok_len hs
      cases a with
      | nil => simp at l
      | cons x a =>
        rw [e2] at e; simp at e; subst e
        rcases hk with rfl | hk
        · exact h.1.1.1 rfl
        · exact absurd h.1.1.2 (UInt64.not_le.2 hk)
theorem plain_cons {f : Nat} {ts a r : List UInt64} (h : plain (f + 1) ts = true) (hs : splitTok ts = some (a, r)) :
    a.headD 0 ≠ 55 ∧ a.headD 0 ≤ 98 ∧ plain f r = true ∧ ts ≠ [] ∧ (∀ k : UInt64, (k = 55 ∨ 98 < k) → a ≠ [k]) ∧ (a == OPTW || a == NONEW || a == SOMEW) = false := by
  simp only [plain, hs, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  refine ⟨h.1.1.1, h.1.1.2, h.2, (by rintro rfl; cases hs), ?_, by simpa using h.1.2⟩
  rintro k hk rfl
  rcases hk with rfl | hk
  · exact h.1.1.1 rfl
  · exact absurd h.1.1.2 (UInt64.not_le.2 hk)
theorem plain_none {f : Nat} {ts : List UInt64} (h : plain (f + 1) ts = true) (hs : splitTok ts = none) : ts = [] := by simpa [plain, hs] using h

theorem dig_id : ∀ (f : Nat) (ts : List UInt64), plain f ts = true → dig f ts = some ts
  | 0, _, h => by cases h
  | f + 1, ts, h => by
    cases hs : splitTok ts with
    | none => rw [plain_none h hs]; simp [dig]
    | some q =>
      obtain ⟨a, r⟩ := q
      obtain ⟨-, -, h3, h4, h5, -⟩ := plain_cons h hs
      simp only [dig, ite_eq_right h4, hs, Option.bind_some]
      rw [ite_eq_right (fun e => h5 55 (.inl rfl) e.1), ite_eq_right (fun e => plain_hd h3 (.inr (by decide)) e.2), dig_id f r h3]
      simp [← splitTok_app hs]
theorem go_id : ∀ (f : Nat) (ts : List UInt64), plain f ts = true → go f ts false false = some ts
  | 0, _, h => by cases h
  | f + 1, ts, h => by
    cases hs : splitTok ts with
    | none => rw [plain_none h hs]; simp [go]
    | some q =>
      obtain ⟨a, r⟩ := q
      obtain ⟨-, h2, h3, h4, h5, h6⟩ := plain_cons h hs
      have hO : opt a = a := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h6; simp [opt, h6]
      have n55 : ¬ r.head? = some 55 := plain_hd h3 (.inl rfl)
      have big : ∀ k : UInt64, 98 < k → ¬ k ≤ a.headD 0 := fun k hk e => absurd (UInt64.le_trans e h2) (UInt64.not_le.2 hk)
      have ne : ∀ k : UInt64, 98 < k → ¬ a = [k] := fun k hk => h5 k (.inr hk)
      simp only [go, hO, ite_eq_right h4, hs, Option.bind_some, Bool.or_self, Bool.false_eq_true, ite_false, go_id f r h3, Option.map_some, ne 107 (by decide), ne 108 (by decide), h5 55 (.inl rfl), or_self, n55,
        and_false, false_and, big 116 (by decide), big 111 (by decide), ne 100 (by decide), ne 102 (by decide), ne 101 (by decide), ne 103 (by decide), ← splitTok_app hs, ite_self]
theorem has_no {l u : UInt64} (hl : 98 < l) : ∀ (f g : Nat) (ts : List UInt64), plain f ts = true → has l u g ts = false
  | 0, _, _, h => by cases h
  | _, 0, _, _ => rfl
  | f + 1, g + 1, ts, h => by
    simp only [has]
    cases hs : splitTok ts with
    | none => rfl
    | some q =>
      obtain ⟨a, r⟩ := q
      obtain ⟨-, h2, h3, -, -, -⟩ := plain_cons h hs
      simp only [has_no hl f g r h3, Bool.or_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact .inl fun e => absurd (UInt64.le_trans e h2) (UInt64.not_le.2 hl)
theorem noOpt : ∀ (f g : Nat) (ts : List UInt64), plain f ts = true → hasOpt g ts = false
  | 0, _, _, h => by cases h
  | _, 0, _, _ => rfl
  | f + 1, g + 1, ts, h => by
    simp only [hasOpt]
    cases hs : splitTok ts with
    | none => rfl
    | some q =>
      obtain ⟨a, r⟩ := q
      obtain ⟨-, -, h3, -, -, h6⟩ := plain_cons h hs
      simp only [h6, noOpt f g r h3, Bool.or_self]
theorem dots_id {ts : List UInt64} (h : plain (ts.length + 1) ts = true) (hl : ts.length < 2 ^ 24) : dots ts = some ts := by
  unfold dots
  rw [dig_id _ _ h, Option.bind_some, go_id _ _ h, Option.bind_some]
  simp only [noOpt _ _ _ h, hasBool, has_no (show (98 : UInt64) < 111 by decide) _ _ _ h, has_no (show (98 : UInt64) < 118 by decide) _ _ _ h, Bool.false_eq_true, ite_false, false_and, not_false_eq_true, and_true]
  exact ite_eq_left hl

end DotSpec
