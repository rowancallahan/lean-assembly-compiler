/- Nano/Lexer/BldSound2: the building stage against `BldSpec`, second part: elements, the words that are handed down, arguments, and the names of the building defs. -/
import Nano.Lexer.BldSound1
import Nano.Lexer.BldLen
namespace BldSpec
open C DsSpec FunSpec CtrSpec LstSpec
open PrjSpec (t164_ok)
variable {t : Buf}

theorem subU {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h)
theorem hdB (i k : UInt64) (hk : k ≠ 0) : ((t.drop i.toNat).head? == some k) = (bget t i == k) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact head_drop t i k hk

/-- a suffix of a slice -/
theorem sfx (P : W) {i j : Nat} (hij : i ≤ j) (hj : j ≤ t.length) : P <:+ slice t i j ↔ (P.length ≤ j - i ∧ slice t (j - P.length) j = P) := by
  have sl := slice_len hij hj
  constructor
  · intro h
    have h1 := h.length_le; rw [sl] at h1
    refine ⟨h1, ?_⟩
    have := List.suffix_iff_eq_drop.1 h
    rw [sl] at this
    rw [this]
    simp only [slice, List.drop_take, List.drop_drop, List.length_drop, List.length_take]
    congr 1
    · omega
    · congr 1; omega
  · rintro ⟨h1, h2⟩
    rw [List.suffix_iff_eq_drop, sl]
    conv => lhs; rw [← h2]
    simp only [slice, List.drop_take, List.drop_drop]
    congr 1
    · omega
    · congr 1; omega

/-- `t436`: the n characters packed in a -/
theorem t436_eq (L : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) : ∀ (n : Nat) (i a : UInt64), i.toNat ≤ e.toNat → (t436 n t i e a == 1) = (slice t i.toNat e.toNat ++ [0] == chars n a)
  | 0, i, a, h => by
    simp only [t436, chars]
    have l := slice_len (t := t) h he
    by_cases c : i = e
    · rw [ite_eq_left (bT c), c]; unfold slice; simp
    · have n : i.toNat ≠ e.toNat := fun x => c (UInt64.toNat_inj.1 x)
      rw [ite_eq_right (bN c)]; symm; rw [show ((0 : UInt64) == 1) = false from rfl, beq_eq_false_iff_ne]
      intro x; have := congrArg List.length x; rw [List.length_append, l] at this; simp at this; omega
  | n + 1, i, a, h => by
    simp only [t436, chars]
    have l := slice_len (t := t) h he
    have e1 : (i + 1).toNat = i.toNat + 1 := addU (k := 1) (by omega) (by decide)
    have e2 : (i + 2).toNat = i.toNat + 2 := addU (k := 2) (by omega) (by decide)
    by_cases c : i + 1 < e
    case neg =>
      have c' := (not_congr UInt64.lt_iff_toNat_lt).1 c
      rw [ite_eq_right c]; symm; rw [show ((0 : UInt64) == 1) = false from rfl, beq_eq_false_iff_ne]
      intro x; have := congrArg List.length x; rw [List.length_append, l] at this
      have q : 1 ≤ (chars n (a >>> 8)).length := by cases n <;> simp [chars]
      simp only [List.length_cons, List.length_nil] at this; omega
    have c' := UInt64.lt_iff_toNat_lt.1 c
    rw [ite_eq_left c, slice_cons (by omega) he, slice_cons (i := i.toNat + 1) (by omega) he, ← BufL.bget_eq_getD, ← e1, ← BufL.bget_eq_getD, e1, ← e2]
    simp only [List.cons_append]
    rw [List.cons_beq_cons, List.cons_beq_cons, ← t436_eq L he n (i + 2) (a >>> 8) (by omega)]
    by_cases x : bget t i = 1
    · by_cases y : bget t (i + 1) = a &&& 255 <;> simp [x, y]
    · simp [x]

theorem res_eq : RES = [[14, 0], 14 :: chars 2 25714, 14 :: chars 3 7234924, 14 :: chars 4 661546348, 14 :: chars 3 7632240, 14 :: chars 4 2003136098, 14 :: chars 5 435845428066, 14 :: chars 4 1952802658, 14 :: chars 4 1952805730, 14 :: chars 5 448613675106, 14 :: chars 3 6714690] := by decide
theorem t437_eq (L : t.length < 16777216) {i e : UInt64} (h : i.toNat ≤ e.toNat) (he : e.toNat ≤ t.length) : (t437 t i e == 1) = RES.contains (14 :: slice t i.toNat e.toNat ++ [0]) := by
  have E := fun n a => t436_eq L he n i a h
  have z : (slice t i.toNat e.toNat ++ [0] == ([0] : W)) = (i == e) := by
    have l := slice_len (t := t) h he
    by_cases c : i = e
    · rw [c]; unfold slice; simp
    · rw [bF c, beq_eq_false_iff_ne]; intro x; have := congrArg List.length x; rw [List.length_append, l] at this; simp at this
      exact c (UInt64.toNat_inj.1 (by omega))
  rw [res_eq]
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, List.cons_append, List.cons_beq_cons, beq_self_eq_true, Bool.true_and, z, ← E]
  have O : ∀ (b : Bool) (x : UInt64), ((if b = true then 1 else x) == 1) = (b || x == 1) := fun b x => by cases b <;> simp
  unfold t437
  rw [show k1 = 1 from rfl]
  simp only [O, show ((0 : UInt64) == 1) = false from rfl, Bool.or_false]

/-- **`t404`: the token is `w.toUInt8`** -/
theorem t404_eq (L : t.length < 16777216) {i j : UInt64} (hij : i.toNat < j.toNat) (hj : j.toNat ≤ t.length) :
    (t404 t i j == 1) = (toU8 (slice t i.toNat j.toNat)).isSome ∧
    (t404 t i j = 1 → toU8 (slice t i.toNat j.toNat) = some (slice t i.toNat (j - 17).toNat ++ [0]) ∧ (j - 17).toNat = j.toNat - 17 ∧ i.toNat + 17 < j.toNat ∧ bget t i = 14) := by
  have hdA : (slice t i.toNat j.toNat).head? = some (bget t i) := by rw [slice_head t _ _ hij hj, BufL.bget_eq_getD]
  have key0 : ((if ((if (bget t i == 14) = true then (if i + 17 < j then (if (bget t (j - 17) == 1) = true then bget t (j - 16) else 0) else 0) else 0) == 46) = true then t284 7 t (j - 15) 15890615721357172 else 0) == 1) = true ↔ ((slice t i.toNat j.toNat).head? = some 14 ∧ TOU8.isSuffixOf (slice t i.toNat j.toNat) = true ∧ 17 < (slice t i.toNat j.toNat).length) := by
    rw [hdA, slice_len (by omega) hj, List.isSuffixOf_iff_suffix, sfx TOU8 (by omega) hj]
    have e17 : (i + 17).toNat = i.toNat + 17 := addU (k := 17) (by omega) (by decide)
    by_cases k14 : bget t i = 14
    case neg => simp [k14]
    by_cases kl : i + 17 < j
    case neg =>
      have := (not_congr UInt64.lt_iff_toNat_lt).1 kl
      simp [k14, kl]; intro _ _; omega
    have kl' := UInt64.lt_iff_toNat_lt.1 kl
    have s17 : (j - 17).toNat = j.toNat - 17 := subU (by simp; omega)
    have s16 : (j - 16).toNat = j.toNat - 16 := subU (by simp; omega)
    have s15 : (j - 15).toNat = j.toNat - 15 := subU (by simp; omega)
    have tl : TOU8 = 1 :: 46 :: chars 7 15890615721357172 := by decide
    have T284 := t284_eq L 7 (j - 15) 15890615721357172 (by omega)
    have c1 := head_bget t (j - 17) (by omega)
    have c2 := head_bget t (j - 16) (by omega)
    rw [s17, show j.toNat - 17 + 1 = (j - 16).toNat by omega] at c1
    rw [show (j - 16).toNat + 1 = (j - 15).toNat by omega] at c2
    have sl : slice t (j.toNat - TOU8.length) j.toNat = TOU8 ↔ TOU8.isPrefixOf (t.drop (j.toNat - 17)) = true := by
      rw [List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]
      simp only [slice, show TOU8.length = 17 from rfl, show j.toNat - (j.toNat - 17) = 17 by omega]
      exact eq_comm
    rw [sl, c1, c2, tl]
    simp only [List.isPrefixOf, ← T284]
    by_cases b1 : bget t (j - 17) = 1
    · by_cases b2 : bget t (j - 16) = 46
      · have lc : (chars 7 15890615721357172).length = 15 := by decide
        simp only [k14, kl, b1, b2, beq_self_eq_true, ite_true, Bool.true_and, beq_iff_eq, List.length_cons, lc]
        exact ⟨fun h => ⟨trivial, ⟨by omega, h⟩, by omega⟩, fun h => h.2.1.2⟩
      · simp [k14, kl, b1, b2, Ne.symm b2]
    · simp [k14, kl, b1, Ne.symm b1]
  -- without nano's own words
  have key : (t404 t i j == 1) = true ↔ ((slice t i.toNat j.toNat).head? = some 14 ∧ TOU8.isSuffixOf (slice t i.toNat j.toNat) = true ∧ 17 < (slice t i.toNat j.toNat).length ∧
      RES.contains ((slice t i.toNat j.toNat).take ((slice t i.toNat j.toNat).length - 17) ++ [0]) = false) := by
    have K : (t404 t i j == 1) = true ↔ (((if ((if (bget t i == 14) = true then (if i + 17 < j then (if (bget t (j - 17) == 1) = true then bget t (j - 16) else 0) else 0) else 0) == 46) = true then t284 7 t (j - 15) 15890615721357172 else 0) == 1) = true ∧ ¬ t437 t (i + 1) (j - 17) = 1) := by
      unfold t404
      split
      · by_cases q : t437 t (i + 1) (j - 17) = 1 <;> simp [q]
      · simp
    have R : (slice t i.toNat j.toNat).head? = some 14 ∧ 17 < (slice t i.toNat j.toNat).length → ((t437 t (i + 1) (j - 17) == 1) = RES.contains ((slice t i.toNat j.toNat).take ((slice t i.toNat j.toNat).length - 17) ++ [0])) := by
      rintro ⟨q1, q2⟩
      rw [slice_len (by omega) hj] at q2 ⊢
      rw [hdA] at q1; injection q1 with q1
      have s17 : (j - 17).toNat = j.toNat - 17 := subU (by simp; omega)
      have e1 : (i + 1).toNat = i.toNat + 1 := addU (k := 1) (by omega) (by decide)
      rw [t437_eq L (by omega) (by omega), s17, e1]
      have : (slice t i.toNat j.toNat).take (j.toNat - i.toNat - 17) = 14 :: slice t (i.toNat + 1) (j.toNat - 17) := by
        rw [← q1, BufL.bget_eq_getD, ← slice_cons (by omega) (by omega)]; unfold slice; rw [List.take_take]; congr 1; omega
      rw [this]
    rw [K, key0]
    constructor
    · rintro ⟨⟨x1, x2, x3⟩, x4⟩; exact ⟨x1, x2, x3, by rw [← R ⟨x1, x3⟩]; exact bF x4⟩
    · rintro ⟨x1, x2, x3, x4⟩; exact ⟨⟨x1, x2, x3⟩, fun q => by rw [← R ⟨x1, x3⟩, q] at x4; exact absurd x4 (by decide)⟩
  constructor
  · rw [Bool.eq_iff_iff, key]; unfold toU8; dsimp only; split <;> simp_all
  · intro h
    have K := key.1 (bT h)
    have hl := K.2.2.1; rw [slice_len (by omega) hj] at hl
    have s17 : (j - 17).toNat = j.toNat - 17 := subU (by simp; omega)
    refine ⟨?_, s17, by omega, by have := K.1; rw [hdA] at this; simpa using this⟩
    unfold toU8; dsimp only; rw [ite_eq_left K, slice_len (by omega) hj, s17]
    simp only [slice, List.take_take]; congr 3; omega

theorem isP (c : UInt64) : ∀ i : UInt64, (nm c).isPrefixOf (t.drop i.toNat) = true → bget t i = 14 := by
  intro i h
  obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 h
  exact (head_drop t i 14 (by decide)).1 (by rw [← hr]; rfl)

/-- **`t406` is `isE`** -/
theorem t406_eq (L : t.length < 16777216) (i : UInt64) : (t406 t i == 1) = isE (t.drop i.toNat) := by
  unfold t406 isE
  rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, -, a1, a2, A, a, sp, sA⟩
  · dsimp only; rw [ite_eq_left (bT c0), sn]; rfl
  dsimp only
  rw [ite_eq_right (bN c0), sp]
  have E := (t404_eq L a1 a2).1
  rw [sA] at E
  dsimp only
  rw [← E, show B = nm 98 from rfl, show C = nm 99 from rfl, ← t400_eq L (by decide), ← t400_eq L (by decide), a.hd]
  have e6 : (A == [6]) = (bget t i == 6) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact a.one 6 (by decide) (by decide)
  rw [e6]
  have z : bget t i ≠ 14 → t404 t i (t147 t i) = 0 := fun h => by unfold t404; simp [h]
  by_cases k5 : bget t i = 5
  · simp [k5]
  by_cases k6 : bget t i = 6
  · rw [z (by rw [k6]; decide)]; simp only [k6]
    by_cases x1 : t400 t (t147 t i) = 98
    · simp [x1]
    by_cases x2 : t400 t (t147 t i) = 99 <;> simp [x1, x2]
  rw [ite_eq_right (bN k5), ite_eq_right (bN k6), show (some (bget t i) == some 5) = false by simpa using k5, bF k6]; simp

/-- the word `q` stands for the words `w` -/
def Lq (t : Buf) (q : UInt64) (w : W) : Prop :=
  (q = 2 ∧ w = O) ∨ (q = 3 ∧ w = P) ∨ (q = 4 ∧ w = [30, 31]) ∨
  (4 < q.toNat ∧ (q >>> 32).toNat ≤ (q &&& 4294967295).toNat ∧ (q &&& 4294967295).toNat ≤ t.length ∧ w = slice t (q >>> 32).toNat (q &&& 4294967295).toNat)

theorem pack {u v : UInt64} (hu : u.toNat < 16777216) (hv : v.toNat < 16777216) : (u * 4294967296 + v) >>> 32 = u ∧ (u * 4294967296 + v) &&& 4294967295 = v ∧ (u * 4294967296 + v).toNat = u.toNat * 4294967296 + v.toNat := by
  have m : (u * 4294967296 + v).toNat = u.toNat * 4294967296 + v.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
  refine ⟨?_, ?_, m⟩
  · rw [← UInt64.toNat_inj, UInt64.toNat_shiftRight, m]; simp [Nat.shiftRight_eq_div_pow]; omega
  · rw [← UInt64.toNat_inj, UInt64.toNat_and, m, show (4294967295 : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem lq_pack {u v : UInt64} (L : t.length < 16777216) (hu : 0 < u.toNat) (huv : u.toNat ≤ v.toNat) (hv : v.toNat ≤ t.length) : Lq t (u * 4294967296 + v) (slice t u.toNat v.toNat) := by
  obtain ⟨p1, p2, p3⟩ := pack (u := u) (v := v) (by omega) (by omega)
  refine .inr (.inr (.inr ⟨by rw [p3]; omega, ?_, ?_, ?_⟩)) <;> simp only [p1, p2] <;> first | exact huv | exact hv

theorem t408_eq (L : t.length < 16777216) {q : UInt64} {w : W} (h : Lq t q w) (o : Buf) : t408 t q o = o ++ w := by
  unfold t408
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, h3, rfl⟩
  · exact t280_nm 113 o
  · exact t280_nm 112 o
  · simp [bpush]
  · have n : ∀ k : UInt64, k.toNat ≤ 4 → ¬ (q == k) = true := fun k hk c => by rw [beq_iff_eq] at c; rw [c] at h1; omega
    rw [ite_eq_right (n 2 (by decide)), ite_eq_right (n 3 (by decide)), ite_eq_right (n 4 (by decide))]
    exact t6_eq _ t _ _ _ L h3 (by omega) (by omega)

theorem t409_eq (L : t.length < 16777216) {q : UInt64} {w : W} (h : Lq t q w) (o : Buf) : t409 t q o = o ++ ([LET] ++ w ++ [9]) := by
  unfold t409; rw [t408_eq L h]; simp [bpush, LET]

/-- the word `p` stands for the words before the last part -/
def Lp (t : Buf) (q p : UInt64) (w : W) : Prop := (p = 0 ∧ w = []) ∨ (p = 1 ∧ ∃ v, Lq t q v ∧ w = [LET] ++ v ++ [9]) ∨ (1 < p.toNat ∧ ∃ v, Lq t p v ∧ w = [LET] ++ v ++ [9])
theorem t411_eq (L : t.length < 16777216) {q p : UInt64} {w : W} (h : Lp t q p w) (o : Buf) : t411 t q p o = o ++ w := by
  unfold t411
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, v, h, rfl⟩ | ⟨h1, v, h, rfl⟩
  · simp
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]; exact t409_eq L h o
  · have n : ∀ k : UInt64, k.toNat ≤ 1 → ¬ (p == k) = true := fun k hk c => by rw [beq_iff_eq] at c; rw [c] at h1; omega
    rw [ite_eq_right (n 0 (by decide)), ite_eq_right (n 1 (by decide))]; exact t409_eq L h o

/-- a parenthesis that starts with a name `%c` ends behind it -/
theorem close_nm (L : t.length < 16777216) {i c k : UInt64} (hi : i.toNat ≤ t.length) (h : (nm k).isPrefixOf (t.drop i.toNat) = true)
    (hc : PrjSpec.close ((t.drop i.toNat).length + 1) (t.drop i.toNat) 0 = some (t.drop c.toNat)) (hl : c.toNat ≤ t.length) : i.toNat + 6 < c.toNat := by
  obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 h
  have len := congrArg List.length hr
  rw [← hr] at hc
  have sp : splitTok (nm k ++ r) = some (nm k, r) := by simp [splitTok, identTok, nm]
  simp only [PrjSpec.close, sp, Option.bind_some, show ¬ nm k = [6] by simp [nm], show ¬ nm k = [7] by simp [nm], ite_false] at hc
  have := close_lt _ _ _ _ hc
  simp [nm] at len this; omega

/-- the words between two positions of a part -/
theorem sl_drop {i j e : Nat} (h1 : i + e ≤ j) (h2 : j ≤ t.length) : sl ((t.drop i).drop e) (t.length - j + 1) = slice t (i + e) (j - 1) := by
  unfold sl slice
  rw [List.length_drop, List.length_drop, List.drop_drop]; congr 1; omega

/-- **`t407` is `simple`** -/
theorem t407_eq (L : t.length < 16777216) (i : UInt64) (o : Buf) (h : (t407 t i o).1 ≠ 0) :
    ∃ w, simple (t.drop i.toNat) = some (w, t.drop (t407 t i o).1.toNat) ∧ (t407 t i o).2 = o ++ w ∧ i.toNat < (t407 t i o).1.toNat ∧ (t407 t i o).1.toNat ≤ t.length := by
  unfold t407 at h ⊢
  unfold simple
  rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, -, a1, a2, A, a, sp, sA⟩
  · dsimp only at h; rw [ite_eq_left (bT c0)] at h; exact absurd rfl h
  dsimp only at h ⊢
  rw [ite_eq_right (bN c0)] at h ⊢
  rw [sp, Option.bind_some]
  have E := t404_eq L a1 a2
  rw [sA] at E
  have cp : ∀ O, t6 16777216 t i (t147 t i) O = O ++ A := fun O => by rw [t6_eq _ t _ _ _ L a2 (by omega) (by omega), sA]
  dsimp only
  rw [a.hd]
  by_cases k5 : bget t i = 5
  · rw [ite_eq_left (bT k5), ite_eq_left (by rw [k5])]; exact ⟨A, rfl, cp o, a1, a2⟩
  rw [ite_eq_right (bN k5)] at h ⊢; rw [ite_eq_right (by simpa using k5)]
  by_cases k4 : t404 t i (t147 t i) = 1
  · obtain ⟨E1, E2, E3, -⟩ := E.2 k4
    rw [ite_eq_left (bT k4), E1]
    refine ⟨_, rfl, ?_, a1, a2⟩
    dsimp only; rw [t6_eq _ t _ _ _ L (by omega) (by omega) (by omega)]; simp [bpush]
  rw [ite_eq_right (bN k4)] at h ⊢
  have En : toU8 A = none := by
    cases hh : toU8 A with
    | none => rfl
    | some v => have := E.1; rw [hh, bF k4] at this; cases this
  rw [En]
  have cc : ((if (bget t i == 6) = true then (if (t400 t (t147 t i) == 99) = true then 98 else t400 t (t147 t i)) else 0) == 98) = true ↔ (bget t i = 6 ∧ (t400 t (t147 t i) = 98 ∨ t400 t (t147 t i) = 99)) := by
    by_cases q : bget t i = 6 <;> by_cases q1 : t400 t (t147 t i) = 99 <;> simp [q, q1]
  by_cases k6 : bget t i = 6 ∧ (t400 t (t147 t i) = 98 ∨ t400 t (t147 t i) = 99)
  case neg =>
    rw [ite_eq_right (mt cc.1 k6)] at h; exact absurd rfl h
  replace cc := cc.2 k6
  rw [ite_eq_left cc] at h
  have BP : B.isPrefixOf (t.drop (t147 t i).toNat) = true ∨ C.isPrefixOf (t.drop (t147 t i).toNat) = true := by
    rw [show B = nm 98 from rfl, show C = nm 99 from rfl, ← t400_eq L (by decide), ← t400_eq L (by decide)]
    exact k6.2.imp (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl)
  dsimp only
  rw [ite_eq_left cc, ite_eq_left ⟨(a.one 6 (by decide) (by decide)).2 k6.1, BP⟩]
  have K := t164_ok L 16777216 ((t.drop (t147 t i).toNat).length + 1) (t147 t i) 0 a2 (by omega) (by simp) (by simp; omega)
  simp only [UInt64.toNat_zero] at K
  dsimp only at h
  cases hc : PrjSpec.close ((t.drop (t147 t i).toNat).length + 1) (t.drop (t147 t i).toNat) 0 with
  | none => rw [hc] at K; exact absurd K h
  | some r =>
    rw [hc] at K; obtain ⟨K1, K2, K3, rfl⟩ := K
    generalize t164 16777216 t (t147 t i) 0 = c at *
    have K4 : (t147 t i).toNat + 6 < c.toNat := BP.elim (fun BP => close_nm L a2 BP hc K3) (fun BP => close_nm L a2 BP hc K3)
    have s1 : (c - 1).toNat = c.toNat - 1 := subU (by simp; omega)
    have s6 : (t147 t i + 6).toNat = (t147 t i).toNat + 6 := addU (k := 6) (by omega) (by decide)
    refine ⟨_, rfl, ?_, by dsimp only; omega, K3⟩
    dsimp only
    rw [ite_eq_right (bN K1), t6_eq _ t _ _ _ L (by omega) (by omega) (by omega), s1, s6, List.length_drop, sl_drop (by omega) K3]

/-- **`t429` is `elems`** -/
theorem t429_eq (L : t.length < 16777216) (h0 : bget t 0 = 14) : ∀ (n f : Nat) (i : UInt64) (o : Buf), t.length - i.toNat < f → i.toNat ≤ t.length → (t429 n t i o).1 ≠ 0 →
    ∃ w, elems f (t.drop i.toNat) = some (w, t.drop (t429 n t i o).1.toNat) ∧ (t429 n t i o).2 = o ++ w ∧ i.toNat < (t429 n t i o).1.toNat ∧ (t429 n t i o).1.toNat ≤ t.length
  | 0, _, _, _, _, _, h => absurd rfl h
  | _, 0, _, _, h, _, _ => by omega
  | n + 1, f + 1, i, o, h1, h2, h => by
    simp only [t429] at h ⊢
    simp only [elems]
    have S := t407_eq L i o
    generalize t407 t i o = q at S h ⊢
    obtain ⟨r, o1⟩ := q
    dsimp only at S h ⊢
    by_cases k31 : bget t r = 31
    · have hl := lt_of_hd (by decide) k31
      have r0 : r ≠ 0 := by rintro rfl; rw [h0] at k31; exact absurd k31 (by decide)
      obtain ⟨w, S1, S2, S3, S4⟩ := S r0
      have e1 := add1 (p := r) (by omega)
      rw [ite_eq_left (bT k31)] at h ⊢
      rw [S1, Option.bind_some, ite_eq_left ((head_drop t r 31 (by decide)).2 k31), tail_drop L hl]
      exact ⟨_, rfl, by rw [S2]; simp [bpush], by dsimp only; omega, by dsimp only; omega⟩
    rw [ite_eq_right (bN k31)] at h ⊢
    by_cases k15 : bget t r = 15
    · have hl := lt_of_hd (by decide) k15
      have r0 : r ≠ 0 := by rintro rfl; rw [h0] at k15; exact absurd k15 (by decide)
      obtain ⟨w, S1, S2, S3, S4⟩ := S r0
      have e1 := add1 (p := r) (by omega)
      rw [ite_eq_left (bT k15)] at h ⊢
      obtain ⟨w', I1, I2, I3, I4⟩ := t429_eq L h0 n f (r + 1) _ (by omega) (by omega) h
      rw [S1, Option.bind_some, ite_eq_right (fun c => k31 ((head_drop t r 31 (by decide)).1 c)), ite_eq_left ((head_drop t r 15 (by decide)).2 k15), tail_drop L hl, I1]
      exact ⟨_, rfl, by rw [I2, S2]; simp [bpush], by omega, I4⟩
    · rw [ite_eq_right (bN k15)] at h; exact absurd rfl h

/-- **`t431` is `puts`** -/
theorem t431_eq (L : t.length < 16777216) : ∀ (n f : Nat) (i d : UInt64) (o : Buf), t.length - i.toNat < n → t.length - i.toNat < f → i.toNat ≤ t.length → d.toNat ≤ i.toNat →
    t431 n t i d o = o ++ puts f (t.drop i.toNat) d.toNat
  | 0, _, _, _, _, h, _, _, _ => by omega
  | _, 0, _, _, _, _, h, _, _ => by omega
  | n + 1, f + 1, i, d, o, h1, h2, h3, h4 => by
    simp only [t431, puts]
    rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, -, a1, a2, A, a, sp, -⟩
    · rw [ite_eq_left (bT c0), sn]; simp
    rw [ite_eq_right (bN c0), sp]
    have IH := fun d o => t431_eq L n f (t147 t i) d o (by omega) (by omega) a2
    dsimp only
    simp only [a.one 31 (by decide) (by decide), a.one 15 (by decide) (by decide), a.one 6 (by decide) (by decide), a.one 7 (by decide) (by decide)]
    generalize bget t i = k at *
    by_cases k31 : k = 31
    · rw [ite_eq_left (bT k31), ite_eq_left k31]; simp
    rw [ite_eq_right (bN k31), ite_eq_right k31, IH _ _ (by rw [dep (by omega)]; repeat' split
                                                            all_goals omega), dep (by omega)]
    rw [← List.append_assoc]; congr 1
    by_cases hd : d = 0
    · subst hd; by_cases k15 : k = 15 <;> simp [k15, bpush, PUT]
    · have := dn0 hd; simp [hd, this]

/-- **`t410` is `atom`** -/
theorem t410_eq (L : t.length < 16777216) {i : UInt64} {A : W} (a1 : i.toNat < (t147 t i).toNat) (a2 : (t147 t i).toNat ≤ t.length) (a : At t i A) (sA : slice t i.toNat (t147 t i).toNat = A) :
    (t410 t i (t147 t i) == 1) = atom A := by
  unfold t410 atom
  have oB : ∀ x, x ≠ 5 → x ≠ 14 → (A == [x]) = (bget t i == x) := fun x h5 h14 => by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact a.one x h5 h14
  rw [a.hd, oB 43 (by decide) (by decide), oB 111 (by decide) (by decide), oB 112 (by decide) (by decide), t2_eq t _ _ L a1 a2, t3_eq t _ _ L a1 a2, sA]
  dsimp only
  generalize bget t i = k at *
  by_cases k14 : k = 14
  · subst k14; by_cases m : A = MATCH <;> by_cases w : A = WITH <;> simp [m, w]
  by_cases k5 : k = 5
  · subst k5; simp
  by_cases k43 : k = 43
  · subst k43; simp
  by_cases k111 : k = 111
  · subst k111; simp
  by_cases k112 : k = 112
  · subst k112; simp
  rw [bF k14, bF k5, bF k43, bF k111, bF k112, show (some k == some 14) = false by simpa using k14, show (some k == some 5) = false by simpa using k5]; rfl

/-- **`t432` is `argS`** -/
theorem t432_eq (L : t.length < 16777216) (i : UInt64) : (t432 t i == 1) = argS (t.drop i.toNat) := by
  unfold t432 argS
  rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, -, a1, a2, A, a, sp, sA⟩
  · dsimp only; rw [ite_eq_left (bT c0), sn]; rfl
  dsimp only
  rw [ite_eq_right (bN c0), sp]
  have oB : ∀ x, x ≠ 5 → x ≠ 14 → (A == [x]) = (bget t i == x) := fun x h5 h14 => by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact a.one x h5 h14
  dsimp only
  rw [← t410_eq L a1 a2 a sA, oB 30 (by decide) (by decide), oB 6 (by decide) (by decide)]
  by_cases k30 : bget t i = 30
  · simp [k30]
  by_cases k6 : bget t i = 6
  · simp [k6]
  rw [bF k30, bF k6]; simp

/-- **`t412` is `fnW`** -/
theorem t412_eq (L : t.length < 16777216) {i : UInt64} {A : W} (a1 : i.toNat < (t147 t i).toNat) (a2 : (t147 t i).toNat ≤ t.length) (a : At t i A) (sA : slice t i.toNat (t147 t i).toNat = A) :
    (t412 t i (t147 t i) == 1) = fnW A := by
  unfold t412 fnW
  have hD : A.headD 0 = bget t i := by have := a.hd; cases A with | nil => cases this | cons x l => simpa using this
  rw [a.hd, hD, t3_eq t _ _ L a1 a2, sA]
  dsimp only
  generalize bget t i = k at *
  by_cases k14 : k = 14
  · subst k14; by_cases w : A = WITH <;> simp [w]
  by_cases k5 : k = 5
  · subst k5; simp
  rw [bF k14, bF k5, show (some k == some 14) = false by simpa using k14, show (some k == some 5) = false by simpa using k5]
  simp only [Bool.false_eq_true, ite_false, Bool.false_and, Bool.false_or]
  by_cases l1 : k < 39
  · rw [ite_eq_left l1]
    have := UInt64.lt_iff_toNat_lt.1 l1
    symm; simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false]
    simp only [← UInt64.toNat_inj]; simp at this ⊢; omega
  rw [ite_eq_right l1]
  have n1 := (not_congr UInt64.lt_iff_toNat_lt).1 l1
  by_cases l2 : k < 48
  · rw [ite_eq_left l2]
    have := UInt64.lt_iff_toNat_lt.1 l2
    symm; simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false]
    simp only [← UInt64.toNat_inj]; simp at n1 this ⊢; omega
  rw [ite_eq_right l2]
  have n2 := (not_congr UInt64.lt_iff_toNat_lt).1 l2
  by_cases k111 : k = 111
  · subst k111; simp
  by_cases k112 : k = 112
  · subst k112; simp
  rw [bF k111, bF k112]
  symm; simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, k111, k112]
  simp only [← UInt64.toNat_inj]; simp at n1 n2 ⊢; omega

/-! ### the table of the building defs -/

theorem ident_loc : ∀ {l w r : W}, identTok l = some (w, r) → ∀ r', identTok (w ++ r') = some (w, r') := by
  intro l
  induction l using identTok.induct with
  | case1 r0 => intro w r h r'; simp only [identTok] at h; cases h; simp [identTok]
  | case2 b r0 ih =>
    intro w r h r'; simp only [identTok] at h
    obtain ⟨⟨w1, r1⟩, h1, h⟩ := Option.map_eq_some_iff.1 h; cases h
    simp only [List.cons_append, identTok, ih h1 r', Option.map_some]
  | case3 => intro w r h; simp_all [identTok]
/-- whether words are a token does not depend on what follows -/
theorem tok_loc {ts a r : W} (h : splitTok ts = some (a, r)) (r' : W) : splitTok (a ++ r') = some (a, r') := by
  cases ts with
  | nil => simp [splitTok] at h
  | cons k l =>
    simp only [splitTok] at h
    split at h
    · split at h
      · rename_i k5 h8; cases h
        simp only [List.cons_append, splitTok, k5, ite_true, List.length_append, List.length_take]
        rw [ite_eq_left (by omega)]
        have : (l.take 8).length = 8 := by simp; omega
        simp [this]
      · cases h
    split at h
    · rename_i k5 k14
      obtain ⟨⟨w, r1⟩, h1, h⟩ := Option.map_eq_some_iff.1 h; cases h
      simp only [List.cons_append, splitTok, k5, k14, ite_false, ite_true, ident_loc h1 r', Option.map_some]
      simp
    · rename_i k5 k14; cases h; simp [splitTok, k5, k14]

/-- `t413`: the words `[i, j)` of `t` stand at `p` in `s` -/
theorem t413_eq {s : Buf} (L : t.length < 16777216) (Ls : s.length < 16777216) {j : UInt64} (hj : j.toNat ≤ t.length) : ∀ (n : Nat) (p i : UInt64), j.toNat - i.toNat < n → i.toNat ≤ j.toNat → p.toNat ≤ s.length →
    (t413 n s p t i j == 1) = (slice t i.toNat j.toNat).isPrefixOf (s.drop p.toNat)
  | 0, _, _, h, _, _ => by omega
  | n + 1, p, i, h1, h2, h3 => by
    simp only [t413]
    by_cases hl : i < j
    case neg =>
      have := (not_congr UInt64.lt_iff_toNat_lt).1 hl
      rw [ite_eq_right hl, show slice t i.toNat j.toNat = [] by unfold slice; rw [show j.toNat - i.toNat = 0 by omega]; rfl]; rfl
    have hl' := UInt64.lt_iff_toNat_lt.1 hl
    rw [ite_eq_left hl, slice_cons hl' hj]
    by_cases hp : p < bsize s
    case neg =>
      have := (not_congr (lt_bsize Ls)).1 hp
      rw [ite_eq_right hp, List.drop_eq_nil_of_le (by omega)]; rfl
    have hp' := (lt_bsize Ls).1 hp
    have e1 := add1 (p := p) (by omega); have e2 := add1 (p := i) (by omega)
    rw [ite_eq_left hp, head_bget s p hp', ← e1, ← e2, ← BufL.bget_eq_getD]
    simp only [List.isPrefixOf]
    rw [← t413_eq L Ls hj n (p + 1) (i + 1) (by omega) (by omega) (by omega)]
    by_cases c : bget s p = bget t i
    · rw [ite_eq_left (bT c), c]; simp
    · rw [ite_eq_right (bN c), bF (Ne.symm c)]; rfl

/-- a whole token -/
def Tk (n : W) : Prop := n ≠ [] ∧ ∀ r, splitTok (n ++ r) = some (n, r)
theorem tk_pfx {a n r : W} (ha : Tk a) (hn : Tk n) : a.isPrefixOf (n ++ r) = (a == n) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨r', h⟩
    have h1 := ha.2 r'; rw [h, hn.2 r] at h1; injection h1 with h1; injection h1 with h1; exact h1.symm
  · rintro rfl; exact List.prefix_append _ _

/-- `t414`: one of the names -/
theorem t414_eq {s : Buf} (L : t.length < 16777216) (Ls : s.length < 16777216) {i : UInt64} {A : W} (a1 : i.toNat < (t147 t i).toNat) (a2 : (t147 t i).toNat ≤ t.length) (hA : Tk A) (sA : slice t i.toNat (t147 t i).toNat = A) :
    ∀ (n : Nat) (p : UInt64) (ds : Defs), s.length - p.toNat < n → p.toNat ≤ s.length → s.drop p.toNat = ds.flatten → (∀ d ∈ ds, Tk d) → (t414 n s p t i (t147 t i) == 1) = ds.contains A
  | 0, _, _, h, _, _, _ => by omega
  | n + 1, p, ds, h1, h2, h3, h4 => by
    simp only [t414]
    cases ds with
    | nil =>
      have : s.length ≤ p.toNat := by have := congrArg List.length h3; simp at this; omega
      rw [ite_eq_right (fun c => by have := (lt_bsize Ls).1 c; omega)]; rfl
    | cons d ds =>
      have hd := h4 d (by simp)
      have hp : p.toNat < s.length := by
        have := congrArg List.length h3; simp at this; have := List.length_pos_iff.2 hd.1; omega
      rw [ite_eq_left ((lt_bsize Ls).2 hp), t413_eq L Ls a2 _ _ _ (by omega) (by omega) h2, sA, h3, List.flatten_cons, tk_pfx hA hd, List.contains_cons]
      by_cases c : A = d
      · rw [ite_eq_left (by simpa using c)]; simp [c]
      have c' : (A == d) = false := by simpa using c
      rw [c', ite_eq_right (by decide), Bool.false_or]
      have sd := hd.2 ds.flatten
      rw [← List.flatten_cons, ← h3] at sd
      by_cases r0 : t0 s p = 0
      · rw [DsSpec.t0_none s p Ls hp r0] at sd; cases sd
      have b := at_tok s p Ls hp r0
      have b1 := b.lt; have b2 := b.le
      rw [b.sp] at sd; injection sd with sd; injection sd with _ sd
      rw [ite_eq_right (bN r0)]
      exact t414_eq L Ls a1 a2 hA sA n (t0 s p) ds (by omega) b2 sd (fun x hx => h4 x (by simp [hx]))

/-- what `s` says about the context -/
structure RepS (t s : Buf) (cx : Cx) : Prop where
  len : s.length < 16777216
  three : 3 ≤ s.length
  ds : s.drop 3 = cx.ds.flatten
  tk : ∀ d ∈ cx.ds, Tk d
  hd : ∀ d ∈ cx.ds, d.head? = some 14
  inp : Rng t (bget s 1) (bget s 2) cx.inp
  gle : (bget s 0).toNat ≤ s.length
  self : (cx.self = [] ∧ s.drop (bget s 0).toNat = []) ∨ (Tk cx.self ∧ ∃ r, s.drop (bget s 0).toNat = cx.self ++ r)

theorem at_tk {i : UInt64} {A : W} (a : At t i A) : Tk A := by
  refine ⟨?_, tok_loc a.sp⟩
  intro e; have h := a.hd; rw [e] at h; cases h

theorem in_ds (L : t.length < 16777216) {s : Buf} {cx : Cx} (S : RepS t s cx) {i : UInt64} {A : W} (a1 : i.toNat < (t147 t i).toNat) (a2 : (t147 t i).toNat ≤ t.length) (hA : Tk A)
    (sA : slice t i.toNat (t147 t i).toNat = A) : (t414 16777216 s 3 t i (t147 t i) == 1) = cx.ds.contains A :=
  t414_eq L S.len a1 a2 hA sA 16777216 3 cx.ds (by have := S.len; omega) S.three S.ds S.tk

theorem is_self (L : t.length < 16777216) {s : Buf} {cx : Cx} (S : RepS t s cx) {i : UInt64} {A : W} (a1 : i.toNat < (t147 t i).toNat) (a2 : (t147 t i).toNat ≤ t.length) (hA : Tk A)
    (sA : slice t i.toNat (t147 t i).toNat = A) : (t413 16777216 s (bget s 0) t i (t147 t i) == 1) = (A == cx.self) := by
  rw [t413_eq L S.len a2 _ _ _ (by omega) (by omega) S.gle, sA]
  rcases S.self with ⟨h1, h2⟩ | ⟨h1, r, h2⟩
  · rw [h1, h2]; cases A with | nil => exact absurd rfl hA.1 | cons x l => rfl
  · rw [h2, tk_pfx hA h1]

theorem is_inp (L : t.length < 16777216) {s : Buf} {cx : Cx} (S : RepS t s cx) {i : UInt64} {A : W} (a1 : i.toNat < (t147 t i).toNat) (a2 : (t147 t i).toNat ≤ t.length) (hA : Tk A)
    (sA : slice t i.toNat (t147 t i).toNat = A) : t150 t i (t147 t i) (bget s 1) (bget s 2) = 1 ↔ A = cx.inp := by
  rcases S.inp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h1, h2, h3]
    constructor
    · intro h; exfalso; unfold t150 at h
      have e : t147 t i - i ≠ 0 := by intro e; have := congrArg UInt64.toNat e; rw [subU (by omega)] at this; simp at this; omega
      rw [ite_eq_right (by simpa using e)] at h; exact absurd h (by decide)
    · intro h; exact absurd h hA.1
  · rw [t150_eq t _ _ _ _ L (by omega) a2 (by omega) h2, sA, ← h3]

end BldSpec
