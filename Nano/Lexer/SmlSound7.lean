/- Nano/Lexer/SmlSound7: the code of the small forms (Nano/Lexer/Sml4.lean) against `SmlSpec`, part 7: one type (`t528` against `ty`). -/
import Nano.Lexer.SmlSound6
import Nano.Lexer.PrjSound
namespace SmlSpec
open C DsSpec FunSpec CtrSpec
variable {t : Buf}

/-- the name `Option` -/
theorem op_at (T : t.length < 16777216) {e i : UInt64} {L : List W} (h : TokIn t e i L) : (t538 t e i == 1) = true ↔ L.head? = some OP := by
  unfold t538
  cases L with
  | nil => have h : i = e := h; subst h; rw [ite_eq_right (UInt64.lt_irrefl i)]; simp
  | cons a L =>
    rw [ite_eq_left h.lt]
    simp only [List.head?_cons, Option.some.injEq]
    by_cases c14 : ¬ bget t i = 14
    · rw [ite_eq_right (by simpa using c14)]
      refine ⟨fun h => by simp at h, ?_⟩
      rintro rfl; have := h.head; simp [OP] at this; exact absurd this.symm c14
    have c14 := Decidable.not_not.1 c14
    rw [ite_eq_left (bT c14), h.2.2.2.1]
    have hz : t0 t i ≠ 0 := by have := h.2.1; intro z; rw [z] at this; simp at this
    have a := FunSpec.at_tok t i T h.1 hz
    have e1 : (i + 1).toNat = i.toNat + 1 := add1 (by have := h.1; omega)
    have ch : (14 : UInt64) :: LstSpec.chars 6 121424789663823 = OP := by decide
    have dr : t.drop i.toNat = 14 :: t.drop (i + 1).toNat := by rw [drop_cons' h.1, ← BufL.bget_eq_getD, c14, e1]
    rw [LstSpec.t284_eq T 6 (i + 1) _ (by have := h.1; omega), List.isPrefixOf_iff_prefix]
    constructor
    · rintro ⟨r, hr⟩
      have : t.drop i.toNat = OP ++ r := by rw [dr, ← hr, ← ch]; rfl
      have sp := a.sp; rw [this] at sp
      have : splitTok (OP ++ r) = some (OP, r) := tk_op r
      rw [this] at sp; injection sp with sp; injection sp with sp; exact sp.symm
    · intro h
      have : OP <+: t.drop i.toNat := by rw [← h]; unfold slice; exact List.take_prefix _ _
      rw [dr, ← ch] at this; exact (List.cons_prefix_cons.1 this).2

/-! ### the steps -/
variable {n : Nat} {e i h k c m : UInt64} {w : Buf}
/-- the word at i -/
def hd (t : Buf) (e i : UInt64) : UInt64 := if i < e then bget t i else 0
/-- the single words of a type -/
def one1 (a : UInt64) : Bool := (if a == 14 then k1 else if a == 3 then k1 else if a == 4 then k1 else if a == 35 then k1 else if a == 36 then k1 else if a == 38 then k1 else if a == 135 then k1 else if a == 113 then 1 else 0) == 1
theorem gd (L : w.length < 2 ^ 60) (h0 : t528 n t e i w h k c m ≠ []) : w.length < 16777216 ∧ ∃ n', n = n' + 1 := by
  cases n with
  | zero => exact absurd rfl h0
  | succ n =>
    refine ⟨?_, n, rfl⟩
    rw [t528] at h0; dsimp only at h0
    by_cases x : bsize w < 16777216
    · have := UInt64.lt_iff_toNat_lt.1 x; rw [szN (by omega)] at this; exact this
    · rw [ite_eq_right x] at h0; exact absurd rfl h0
theorem gl (L : w.length < 16777216) : bsize w < 16777216 := UInt64.lt_iff_toNat_lt.2 (by rw [szN (by omega)]; exact L)
theorem s_par (L : w.length < 16777216) (hi : i < e) (ha : hd t e i = 6) : t528 (n + 1) t e i w h k c 0 = t528 n t e (t0 t i) (w ++ [1, k, c]) h (bsize w) (bsize w + 3) 0 := by
  unfold hd at ha; rw [t528]; dsimp only
  rw [ite_eq_left (gl L), ite_eq_left (by rfl), ha, ite_eq_left (by rfl), ite_eq_left hi]; simp [t26, bpush]
theorem s_list (L : w.length < 16777216) (hi : i < e) (ha : hd t e i = 37) : t528 (n + 1) t e i w h k c 0 = if (hd t e (t0 t i) == 38) = true then t528 n t e (t0 t i + 1) (w ++ [37, 38]) h k c 1 else w ++ [0] := by
  unfold hd at ha ⊢; rw [t528]; dsimp only
  rw [ite_eq_left (gl L), ite_eq_left (by rfl), ha, ite_eq_right (by decide), ite_eq_left (by rfl), ite_eq_left hi]; simp [t26, bpush]
theorem s_op (L : w.length < 16777216) (hi : i < e) (h6 : hd t e i ≠ 6) (h37 : hd t e i ≠ 37) (ho : (t538 t e i == 1) = true) : t528 (n + 1) t e i w h k c 0 =
    if ((if hd t e (t0 t i) == 37 then 1 else t538 t e (t0 t i)) == 1) = true then w ++ [0] else t528 n t e (t0 t i) (t6 16777216 t i (t0 t i) w) h k c 0 := by
  unfold hd at h6 h37 ⊢; rw [t528]; dsimp only
  rw [ite_eq_left (gl L), ite_eq_left (by rfl), ite_eq_right (by simpa using h6), ite_eq_right (by simpa using h37), ite_eq_left ho, ite_eq_left hi]; rfl
theorem s_one (L : w.length < 16777216) (h6 : hd t e i ≠ 6) (h37 : hd t e i ≠ 37) (ho : ¬ (t538 t e i == 1) = true) : t528 (n + 1) t e i w h k c 0 =
    if one1 (hd t e i) = true then t528 n t e (if i < e then t0 t i else i) (t6 16777216 t i (if i < e then t0 t i else i) w) h k c 1 else w ++ [0] := by
  unfold hd at h6 h37 ⊢; rw [t528]; dsimp only
  rw [ite_eq_left (gl L), ite_eq_left (by rfl), ite_eq_right (by simpa using h6), ite_eq_right (by simpa using h37), ite_eq_right ho]; rfl
theorem s_times (L : w.length < 16777216) (ha : hd t e i = 16) : t528 (n + 1) t e i w h k c 1 = t528 n t e (i + 1) (w ++ [2, k, c]) h (bsize w) (bsize w + 3) 0 := by
  unfold hd at ha; rw [t528]; dsimp only
  rw [ite_eq_left (gl L), ite_eq_right (by decide), ha, ite_eq_left (by rfl)]; simp [t26, bpush]
theorem s_end (L : w.length < 16777216) (ha : hd t e i ≠ 16) : t528 (n + 1) t e i w h 0 c 1 = w ++ [h, c, i] := by
  unfold hd at ha; rw [t528]; dsimp only
  rw [ite_eq_left (gl L), ite_eq_right (by decide), ite_eq_right (by simpa using ha), ite_eq_left (by rfl)]; simp [t26, bpush]
/-- a pair ends -/
theorem s_pair (L : w.length < 16777216) (ha : hd t e i ≠ 16) (hk : k ≠ 0) (h2 : bget w k = 2) : t528 (n + 1) t e i w h k c 1 =
    if (t525 16777216 w h (bget w (k + 2)) k c (bsize w) == 0) = true then
      t528 n t e i (t527 (if h == 0 then 1 else bget w (h + 1) + 1) (w ++ [h, if h == 0 then 1 else bget w (h + 1) + 1, bget w (k + 2), k, c, bsize w])) (bsize w) (bget w (k + 1)) (bsize w + 6) 1
    else t528 n t e i (t527 (t525 16777216 w h (bget w (k + 2)) k c (bsize w)) w) h (bget w (k + 1)) (bsize w) 1 := by
  unfold hd at ha; rw [t528]; dsimp only
  rw [ite_eq_left (gl L), ite_eq_right (by decide), ite_eq_right (by simpa using ha), ite_eq_right (by simpa using hk), ite_eq_left (bT h2)]; simp only [t26, bpush, List.append_assoc]; rfl
/-- a `)` -/
theorem s_close (L : w.length < 16777216) (ha : hd t e i = 7) (hk : k ≠ 0) (h2 : bget w k ≠ 2) : t528 (n + 1) t e i w h k c 1 =
    if ((if bget w (k + 2) == k then k1 else if t0 w c == bsize w then 1 else 0) == 1) = true then
      t528 n t e (i + 1) (t529 16777216 c (bsize w) (t529 16777216 (bget w (k + 2)) k w)) h (bget w (k + 1)) (bsize w) 1
    else t528 n t e (i + 1) (t529 16777216 c (bsize w) (t529 16777216 (bget w (k + 2)) k w ++ [6]) ++ [7]) h (bget w (k + 1)) (bsize w) 1 := by
  unfold hd at ha; rw [t528]; dsimp only
  rw [ite_eq_left (gl L), ite_eq_right (by decide), ha, ite_eq_right (by decide), ite_eq_right (by simpa using hk), ite_eq_right (by simpa using h2), ite_eq_left (by rfl)]; rfl
theorem s_bad (L : w.length < 16777216) (ha : hd t e i ≠ 16) (h7 : hd t e i ≠ 7) (hk : k ≠ 0) (h2 : bget w k ≠ 2) : t528 (n + 1) t e i w h k c 1 = w ++ [0] := by
  unfold hd at ha h7; rw [t528]; dsimp only
  rw [ite_eq_left (gl L), ite_eq_right (by decide), ite_eq_right (by simpa using ha), ite_eq_right (by simpa using hk), ite_eq_right (by simpa using h2), ite_eq_right (by simpa using h7)]; rfl

theorem hd_eq (T : t.length < 16777216) {L : List W} (h : TokIn t e i L) {c : UInt64} (c0 : c ≠ 0) (c5 : c ≠ 5) (c14 : c ≠ 14) : hd t e i = c ↔ L.head? = some [c] := by
  rw [← wordAt' T h c0 c5 c14, beq_iff_eq]; rfl

/-! ### one type -/
/-- no type: the last word is 0 -/
def Fail (w res : Buf) : Prop := ∃ X, res = w ++ X ++ [0] ∧ (w ++ X).length < 2 ^ 60
/-- a type was read: the walk goes on behind it, and its words `Y` stand at the end, behind the words `pre` of the same part -/
def Done (t : Buf) (e : UInt64) (w : Buf) (pre : W) (k : UInt64) (T1 : Tab) (Y : W) (r : List W) (res : Buf) : Prop :=
  ∃ n' X h' c' i', res = t528 n' t e i' (w ++ X) h' k c' 1 ∧ (w ++ X).length < 2 ^ 60 ∧ RT (w ++ X) h' T1.reverse ∧ TokIn t e i' r ∧ c'.toNat ≤ (w ++ X).length ∧ slice (w ++ X) c'.toNat (w ++ X).length = pre ++ Y ∧ i' ≠ 0
theorem Fail.app {w Y res : Buf} (h : Fail (w ++ Y) res) : Fail w res := by obtain ⟨X, h1, h2⟩ := h; exact ⟨Y ++ X, by rw [h1, List.append_assoc w], by rw [← List.append_assoc]; exact h2⟩

/-- behind `Option` a type of more than one word is in parentheses -/
def wr (pre : W) (A : List W) : W := if pre = [] ∨ A.length = 1 then A.flatten else 6 :: A.flatten ++ [7]
def Ok (t : Buf) (e : UInt64) (w : Buf) (pre : W) (k : UInt64) (ts : List W) (c : Bool) (o : Option (List W × Tab × List W)) (res : Buf) : Prop := match o with
  | none => Fail w res
  | some (A, T1, r) => Done t e w pre k T1 (if c then A.flatten else wr pre A) r res ∧ Tks A ∧ A ≠ [] ∧ Tks r ∧ r.length < ts.length ∧ (c = true → r.head? ≠ some [16])

theorem one_eq (T : t.length < 16777216) {a : W} {L : List W} (h : TokIn t e i (a :: L)) (h37 : hd t e i ≠ 37) :
    one1 (hd t e i) = true ↔ (isNm a = true ∨ ([[3], [4], [35], [36], [38], [135], [113]] : List W).contains a = true) := by
  have o := fun (c : UInt64) (h1 : c ≠ 5) (h2 : c ≠ 14) => h.one T c h1 h2
  have e1 : hd t e i = bget t i := by unfold hd; rw [ite_eq_left h.lt]
  rw [e1, isNm_iff h]
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq, o 3 (by decide) (by decide), o 4 (by decide) (by decide), o 35 (by decide) (by decide), o 36 (by decide) (by decide),
    o 38 (by decide) (by decide), o 135 (by decide) (by decide), o 113 (by decide) (by decide)]
  generalize bget t i = b
  unfold one1
  by_cases c1 : b = 14; · simp [c1, k1]
  by_cases c2 : b = 3; · simp [c2, k1]
  by_cases c3 : b = 4; · simp [c3, k1]
  by_cases c4 : b = 35; · simp [c4, k1]
  by_cases c5 : b = 36; · simp [c5, k1]
  by_cases c6 : b = 38; · simp [c6, k1]
  by_cases c7 : b = 135; · simp [c7, k1]
  by_cases c8 : b = 113; · simp [c8, k1]
  simp [c1, c2, c3, c4, c5, c6, c7, c8]

/-- the one-word test for the words from `c` to the end of `w` -/
theorem single (L : w.length < 16777216) {A : List W} (hA : Tks A) (h0 : A ≠ []) (hc : c.toNat ≤ w.length) (hs : slice w c.toNat w.length = A.flatten) : (t0 w c == bsize w) = true ↔ A.length = 1 := by
  have z := szN (w := w) (by omega)
  have d : w.drop c.toNat = A.flatten := by rw [← hs]; unfold slice; rw [List.take_of_length_le (by simp)]
  have k := tokIn_drop L z A c hA hc d
  cases A with
  | nil => exact absurd rfl h0
  | cons a A =>
    rw [beq_iff_eq]
    have n := nil_iff k.2.2.2.2
    constructor
    · intro x; rw [n.2 x.symm]; rfl
    · intro x; exact (n.1 (List.eq_nil_of_length_eq_zero (by simpa using x))).symm

theorem ty_ok (T : t.length < 16777216) (he : e.toNat ≤ t.length) : ∀ (f : Nat) (co : Bool) (ts : List W) (tb : Tab) (n : Nat) (i h k c : UInt64) (w : Buf) (pre : W),
    TokIn t e i ts → Tks ts → w.length < 2 ^ 60 → 0 < w.length → RT w h tb.reverse → 2 * ts.length + (if co then 2 else 1) ≤ f → c.toNat ≤ w.length → slice w c.toNat w.length = pre → (co = true → pre = []) →
    (pre ≠ [] → ts.head? ≠ some [37] ∧ ts.head? ≠ some OP) → t528 n t e i w h k c 0 ≠ [] → Ok t e w pre k ts co (ty f co tb ts) (t528 n t e i w h k c 0)
  | 0, co, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf, _, _, _, _, _ => by split at hf <;> omega
  | f + 1, false, ts, tb, n, i, h, k, c, w, pre, hi, ht, hw, hw0, hr, hf, hc, hs, _, hp, hne => by
    obtain ⟨L, n, rfl⟩ := gd hw hne
    have zz := szN (w := w) (by omega)
    have app1 : ∀ X : Buf, X.length ≤ 2 ^ 30 → (w ++ X).length < 2 ^ 60 := fun X h => by rw [List.length_append]; omega
    have bad : Fail w (w ++ [0]) := ⟨[], by simp, by simpa using hw⟩
    have tail : ∀ X : W, slice (w ++ X) c.toNat (w ++ X).length = pre ++ X := by
      intro X; rw [← hs]; unfold slice
      rw [List.drop_append_of_le_length hc, List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp)]
    cases ts with
    | nil =>
      have h0 : hd t e i = 0 := by have hi : i = e := hi; subst hi; unfold hd; rw [ite_eq_right (UInt64.lt_irrefl i)]
      have no : ¬ (t538 t e i == 1) = true := by rw [op_at T hi]; simp
      rw [s_one L (by rw [h0]; decide) (by rw [h0]; decide) no, h0, ite_eq_right (by decide)]; exact bad
    | cons a r =>
      have h1 := hi.2.2.2.2
      obtain ⟨ta, tr⟩ := tks_cons.1 ht
      simp only [List.length_cons, Bool.false_eq_true, ite_false] at hf
      have hda := fun (c : UInt64) (c0 : c ≠ 0) (c5 : c ≠ 5) (c14 : c ≠ 14) => hd_eq T hi (c := c) c0 c5 c14
      have cpa : t6 16777216 t i (t0 t i) w = w ++ a := tok_cp T hi w
      have al : a.length < 16777216 := by rw [hi.2.2.2.1, slice_len (by have := hi.2.1; omega) hi.2.2.1]; have := hi.2.2.1; omega
      by_cases c6 : hd t e i = 6
      · obtain rfl : a = [6] := by simpa using (hda 6 (by decide) (by decide) (by decide)).1 c6
        rw [s_par L hi.lt c6] at hne ⊢
        have et : ty (f + 1) false tb ([6] :: r) = (ty f true tb r).bind fun (A, t', r) => match r with | [7] :: r => some (A, t', r) | _ => none := by rw [ty]; rfl
        rw [et]
        have z3 : (bsize w + 3).toNat = w.length + 3 := szA (by omega) (by decide)
        have ih := ty_ok T he f true r tb n (t0 t i) h (bsize w) (bsize w + 3) (w ++ [1, k, c]) [] h1 tr (app1 _ (by simp)) (by simp) (hr.app _ (by omega)) (by simp; omega) (by rw [z3]; simp)
          (by rw [z3, show w.length + 3 = (w ++ [1, k, c]).length by simp]; unfold slice; simp) (fun _ => rfl) (fun x => absurd rfl x) hne
        cases hx : ty f true tb r with
        | none => rw [hx] at ih; exact Fail.app ih
        | some v =>
          obtain ⟨A, T1, r1⟩ := v
          rw [hx] at ih
          obtain ⟨⟨n', X, h', c', i', g1, g2, g3, g4, g5, g6, gi⟩, hA, hA0, hr1, hl1, h16⟩ := ih
          simp only [ite_true, List.nil_append] at g6
          rw [g1] at hne ⊢
          obtain ⟨L2, m, rfl⟩ := gd g2 hne
          have es : w ++ [1, k, c] ++ X = w ++ ([1, k, c] ++ X) := List.append_assoc ..
          have b0 : bget (w ++ [1, k, c] ++ X) (bsize w) = 1 := by rw [es, bget_at (j := 0) (by rw [zz]; rfl)]; rfl
          have b1 : bget (w ++ [1, k, c] ++ X) (bsize w + 1) = k := by rw [es, bget_at (j := 1) (szA (by omega) (by decide))]; rfl
          have b2 : bget (w ++ [1, k, c] ++ X) (bsize w + 2) = c := by rw [es, bget_at (j := 2) (szA (by omega) (by decide))]; rfl
          have z0 : bsize w ≠ 0 := fun y => by rw [y] at zz; simp at zz; omega
          have l2 : (w ++ [1, k, c] ++ X).length = w.length + 3 + X.length := by simp; omega
          have zw := szN (w := w ++ [1, k, c] ++ X) (by omega)
          have h7 := hd_eq T g4 (c := 7) (by decide) (by decide) (by decide)
          have n16 : hd t e i' ≠ 16 := mt (hd_eq T g4 (c := 16) (by decide) (by decide) (by decide)).1 (h16 rfl)
          by_cases x : ¬ hd t e i' = 7
          · rw [s_bad L2 n16 x z0 (by rw [b0]; decide)]
            have : (match r1 with | [7] :: r => some (A, T1, r) | _ => none) = none := by
              split
              · exact absurd (h7.2 rfl) x
              · rfl
            simp only [Option.bind_some, this]
            exact ⟨[1, k, c] ++ X, by rw [List.append_assoc w], by rw [← es]; exact g2⟩
          have x := Decidable.not_not.1 x
          obtain ⟨r2, rfl⟩ : ∃ r2, r1 = [7] :: r2 := by
            have := h7.1 x; cases r1 with
            | nil => cases this
            | cons b r => simp at this; subst this; exact ⟨r, rfl⟩
          obtain ⟨-, -, h2⟩ := step1 T (by decide) (by decide) g4
          have cpre : slice (w ++ [1, k, c] ++ X) c.toNat (bsize w).toNat = pre := by rw [es, zz, slice_old (Nat.le_refl _)]; exact hs
          have pl : pre.length ≤ w.length := by rw [← hs]; unfold slice; simp
          have Al : A.flatten.length ≤ (w ++ [1, k, c] ++ X).length := by rw [← g6]; unfold slice; simp
          have c1 := t529_eq 16777216 c (bsize w) (w ++ [1, k, c] ++ X) (by omega) (by omega) (by omega)
          rw [cpre] at c1
          have cA : ∀ Y : Buf, t529 16777216 c' (bsize (w ++ [1, k, c] ++ X)) (w ++ [1, k, c] ++ X ++ Y) = w ++ [1, k, c] ++ X ++ Y ++ A.flatten := by
            intro Y
            rw [t529_eq _ _ _ _ (by rw [zw]; simp only [List.length_append]; omega) (by omega) (by omega), zw, slice_old (Nat.le_refl _), g6]
          have wc : ((if c == bsize w then k1 else if t0 (w ++ [1, k, c] ++ X) c' == bsize (w ++ [1, k, c] ++ X) then 1 else 0) == 1) = true ↔ (pre = [] ∨ A.length = 1) := by
            have p1 : (c == bsize w) = true ↔ pre = [] := by
              rw [beq_iff_eq, ← UInt64.toNat_inj, zz, ← hs, ← List.length_eq_zero_iff]; unfold slice; simp; omega
            have p2 := single L2 hA hA0 g5 g6
            by_cases y : (c == bsize w) = true
            · rw [ite_eq_left y]; exact ⟨fun _ => .inl (p1.1 y), fun _ => by decide⟩
            · rw [ite_eq_right y]
              by_cases y2 : (t0 (w ++ [1, k, c] ++ X) c' == bsize (w ++ [1, k, c] ++ X)) = true
              · rw [ite_eq_left y2]; exact ⟨fun _ => .inr (p2.1 y2), fun _ => by decide⟩
              · rw [ite_eq_right y2]; exact ⟨fun h => by simp at h, fun h => absurd (h.elim p1.2 (fun h => absurd (p2.2 h) y2)) y⟩
          have fin : ∀ Y : W, Y.length ≤ 2 ^ 30 → Y = pre ++ wr pre A → Done t e w pre k T1 (wr pre A) r2 (t528 m t e (i' + 1) (w ++ [1, k, c] ++ X ++ Y) h' k (bsize (w ++ [1, k, c] ++ X)) 1) := by
            intro Y hY e
            have es2 : w ++ [1, k, c] ++ X ++ Y = w ++ ([1, k, c] ++ X ++ Y) := by simp
            refine ⟨m, [1, k, c] ++ X ++ Y, h', bsize (w ++ [1, k, c] ++ X), i' + 1, by rw [es2], ?_, ?_, h2, ?_, ?_, fun z => by have := add1_lt T g4; rw [z] at this; simp at this⟩
            · rw [← es2, List.length_append]; omega
            · rw [← es2]; exact g3.app _ (by omega)
            · rw [← es2, zw]; simp only [List.length_append]; omega
            · rw [← es2, zw, slice_new (by rw [List.length_append]), e]
          simp only [Option.bind_some]
          refine ⟨?_, hA, hA0, (tks_cons.1 hr1).2, by simp at hl1 ⊢; omega, fun y => by cases y⟩
          simp only [Bool.false_eq_true, ite_false]
          rw [s_close L2 x z0 (by rw [b0]; decide), b1, b2, c1]
          by_cases y : pre = [] ∨ A.length = 1
          · rw [ite_eq_left (wc.2 y), cA, List.append_assoc _ pre]
            exact fin _ (by rw [List.length_append]; omega) (by unfold wr; rw [ite_eq_left y])
          · rw [ite_eq_right (mt wc.1 y), List.append_assoc _ pre, cA, List.append_assoc, List.append_assoc]
            exact fin _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by unfold wr; rw [ite_eq_right y]; simp)
      by_cases c37 : hd t e i = 37
      · obtain rfl : a = [37] := by simpa using (hda 37 (by decide) (by decide) (by decide)).1 c37
        have p0 : pre = [] := Decidable.byContradiction fun x => (hp x).1 rfl
        have h38 := hd_eq T h1 (c := 38) (by decide) (by decide) (by decide)
        rw [s_list L hi.lt c37] at hne ⊢
        by_cases x : hd t e (t0 t i) = 38
        · obtain ⟨r2, rfl⟩ : ∃ r2, r = [38] :: r2 := by
            have := h38.1 x; cases r with
            | nil => cases this
            | cons b r => simp at this; subst this; exact ⟨r, rfl⟩
          obtain ⟨-, -, h2⟩ := step1 T (by decide) (by decide) h1
          have tr2 := (tks_cons.1 tr).2
          rw [ite_eq_left (bT x), show ty (f + 1) false tb ([37] :: [38] :: r2) = some ([[37], [38]], tb, r2) by rw [ty]]
          exact ⟨⟨n, [37, 38], h, c, _, rfl, app1 _ (by simp), hr.app _ (by omega), h2, by rw [List.length_append]; omega, by rw [tail, p0]; simp [wr], fun z => by have := add1_lt T h1; rw [z] at this; simp at this⟩,
            by simp only [tks_cons]; exact ⟨tkW_one (by decide) (by decide), tkW_one (by decide) (by decide), tks_nil⟩, by simp, tr2, by simp; try omega, by simp⟩
        · have nr : ∀ r2, r ≠ [38] :: r2 := fun r2 y => x (h38.2 (by rw [y]; rfl))
          rw [ite_eq_right (by simpa using x), show ty (f + 1) false tb ([37] :: r) = none from by
            rw [ty.eq_def]; simp only; split <;> simp_all [OP, isNm]]
          exact bad
      by_cases co : (t538 t e i == 1) = true
      · obtain rfl : a = OP := by simpa using (op_at T hi).1 co
        have p0 : pre = [] := Decidable.byContradiction fun x => (hp x).2 rfl
        have h37' := hd_eq T h1 (c := 37) (by decide) (by decide) (by decide)
        have ho' := op_at T h1
        have cc : ((if hd t e (t0 t i) == 37 then 1 else t538 t e (t0 t i)) == 1) = true ↔ (r.head? = some [37] ∨ r.head? = some OP) := by
          by_cases x : hd t e (t0 t i) = 37
          · rw [ite_eq_left (bT x)]; exact ⟨fun _ => .inl (h37'.1 x), fun _ => by decide⟩
          · rw [ite_eq_right (by simpa using x), ho']; exact ⟨.inr, fun y => y.resolve_left (mt h37'.2 x)⟩
        have et : ty (f + 1) false tb (OP :: r) = if r.head? = some [37] ∨ r.head? = some OP then none else (ty f false tb r).map fun (A, t, r) => (OP :: (if A.length = 1 then A else [[6]] ++ A ++ [[7]]), t, r) := by
          rw [ty.eq_def]; simp only; split <;> first | (rename_i y; simp [OP] at y; done) | simp_all
        rw [s_op L hi.lt c6 c37 co] at hne ⊢
        rw [et]
        by_cases x : r.head? = some [37] ∨ r.head? = some OP
        · rw [ite_eq_left (cc.2 x), ite_eq_left x]; exact bad
        rw [ite_eq_right (mt cc.1 x)] at hne ⊢; rw [ite_eq_right x]
        rw [cpa] at hne ⊢
        have ih := ty_ok T he f false r tb n (t0 t i) h k c (w ++ OP) OP h1 tr (app1 _ (by decide)) (by rw [List.length_append]; omega) (hr.app _ (by omega)) (by simp; omega) (by rw [List.length_append]; omega)
          (by rw [tail, p0]; rfl) (fun y => by cases y) (fun _ => ⟨fun y => x (.inl y), fun y => x (.inr y)⟩) hne
        cases hx : ty f false tb r with
        | none => rw [hx] at ih; exact Fail.app ih
        | some v =>
          obtain ⟨A, T1, r1⟩ := v
          rw [hx] at ih
          obtain ⟨⟨n', X, h', c', i', g1, g2, g3, g4, g5, g6, gi⟩, hA, hA0, hr1, hl1, h16⟩ := ih
          have es : w ++ OP ++ X = w ++ (OP ++ X) := List.append_assoc ..
          rw [es] at g1 g2 g3 g5 g6
          have hA' : Tks (if A.length = 1 then A else [[6]] ++ A ++ [[7]]) := by
            split
            · exact hA
            · simp only [tks_app, tks_cons]; exact ⟨⟨⟨tkW_one (by decide) (by decide), tks_nil⟩, hA⟩, tkW_one (by decide) (by decide), tks_nil⟩
          refine ⟨⟨n', OP ++ X, h', c', i', g1, g2, g3, g4, g5, ?_, gi⟩, tks_cons.2 ⟨tk_op, hA'⟩, by simp, hr1, by simp; omega, by simp⟩
          rw [g6, p0]; simp only [Bool.false_eq_true, ite_false, wr, show ¬ OP = ([] : W) by decide, false_or, true_or, ite_true, List.nil_append]
          split <;> simp
      -- a single word
      have n6 : a ≠ [6] := fun x => c6 ((hda 6 (by decide) (by decide) (by decide)).2 (by rw [x]; rfl))
      have n37 : a ≠ [37] := fun x => c37 ((hda 37 (by decide) (by decide) (by decide)).2 (by rw [x]; rfl))
      have no : a ≠ OP := fun x => co ((op_at T hi).2 (by rw [x]; rfl))
      have et : ty (f + 1) false tb (a :: r) = if isNm a = true ∨ ([[3], [4], [35], [36], [38], [135], [113]] : List W).contains a = true then some ([a], tb, r) else none := by
        rw [ty.eq_def]; simp only; split <;> simp_all
      rw [s_one L c6 c37 co] at hne ⊢
      rw [et]
      by_cases x : isNm a = true ∨ ([[3], [4], [35], [36], [38], [135], [113]] : List W).contains a = true
      · rw [ite_eq_left ((one_eq T hi c37).2 x), ite_eq_left x, ite_eq_left hi.lt, cpa]
        refine ⟨⟨n, a, h, c, t0 t i, rfl, app1 _ (by omega), hr.app _ (by omega), h1, by rw [List.length_append]; omega, by rw [tail]; simp [wr], fun z => by have := hi.2.1; rw [z] at this; simp at this⟩, by rw [tks_cons]; exact ⟨ta, tks_nil⟩, by simp, tr, by simp, by simp⟩
      · rw [ite_eq_right (mt (one_eq T hi c37).1 x), ite_eq_right x]; exact bad
  | f + 1, true, ts, tb, n, i, h, k, c, w, pre, hi, ht, hw, hw0, hr, hf, hc, hs, hcp, hp, hne => by
    have p0 := hcp rfl
    subst p0
    simp only [ite_true] at hf
    have ih := ty_ok T he f false ts tb n i h k c w [] hi ht hw hw0 hr (by simp; omega) hc hs (fun _ => rfl) (fun x => absurd rfl x) hne
    have et : ty (f + 1) true tb ts = (ty f false tb ts).bind fun (A, t, r) => match r with
        | [16] :: r => (ty f true t r).map fun (B, t, r) => match t.findIdx? (· == (A, B)) with | some k => ([tn k], t, r) | none => ([tn t.length], t ++ [(A, B)], r)
        | _ => some (A, t, r) := by rw [ty]; rfl
    rw [et]
    cases hx : ty f false tb ts with
    | none => rw [hx] at ih; exact ih
    | some v =>
    obtain ⟨A, t1, r1⟩ := v
    rw [hx] at ih
    obtain ⟨⟨n1, X1, h1, c1, i1, g1, g2, g3, g4, g5, g6, gi⟩, hA, hA0, hr1, hl1, -⟩ := ih
    have wA : wr [] A = A.flatten := by simp [wr]
    simp only [Bool.false_eq_true, ite_false, List.nil_append, wA] at g6
    have x16 := hd_eq T g4 (c := 16) (by decide) (by decide) (by decide)
    simp only [Option.bind_some]
    by_cases x : ¬ hd t e i1 = 16
    · split
      · exact absurd (x16.2 rfl) x
      · exact ⟨⟨n1, X1, h1, c1, i1, g1, g2, g3, g4, g5, by simpa using g6, gi⟩, hA, hA0, hr1, hl1, fun _ => mt x16.2 x⟩
    have x := Decidable.not_not.1 x
    obtain ⟨r2, rfl⟩ : ∃ r2, r1 = [16] :: r2 := by
      have := x16.1 x; cases r1 with
      | nil => cases this
      | cons b r => simp at this; subst this; exact ⟨r, rfl⟩
    obtain ⟨-, -, hi2⟩ := step1 T (by decide) (by decide) g4
    rw [g1] at hne ⊢
    obtain ⟨L1, m1, rfl⟩ := gd g2 hne
    rw [s_times L1 x] at hne ⊢
    simp only [List.length_cons] at hl1
    generalize hW : w ++ X1 = w1 at g2 g3 g5 g6 L1 hne ⊢
    have w10 : 0 < w1.length := by rw [← hW, List.length_append]; omega
    have z1 := szN (w := w1) (by omega)
    have z3 : (bsize w1 + 3).toNat = w1.length + 3 := szA (by omega) (by decide)
    have ih2 := ty_ok T he f true r2 t1 m1 (i1 + 1) h1 (bsize w1) (bsize w1 + 3) (w1 ++ [2, k, c1]) [] hi2 (tks_cons.1 hr1).2 (by simp; omega) (by simp) (g3.app _ (by omega)) (by simp; omega) (by rw [z3]; simp)
      (by rw [z3, show w1.length + 3 = (w1 ++ [2, k, c1]).length by simp]; unfold slice; simp) (fun _ => rfl) (fun x => absurd rfl x) hne
    have back : ∀ {res}, Fail w1 res → Fail w res := fun h => by rw [← hW] at h; exact h.app
    simp only
    cases hy : ty f true t1 r2 with
    | none => rw [hy] at ih2; exact back ih2.app
    | some v =>
    obtain ⟨B, t2, r3⟩ := v
    rw [hy] at ih2
    obtain ⟨⟨n2, X2, h2, c2, i2, k1, k2, k3, k4, k5, k6, ki⟩, hB, hB0, hr3, hl3, h16⟩ := ih2
    simp only [ite_true, List.nil_append] at k6
    rw [k1] at hne ⊢
    obtain ⟨L2, m2, rfl⟩ := gd k2 hne
    have n16 : hd t e i2 ≠ 16 := mt (hd_eq T k4 (c := 16) (by decide) (by decide) (by decide)).1 (h16 rfl)
    have es : w1 ++ [2, k, c1] ++ X2 = w1 ++ ([2, k, c1] ++ X2) := List.append_assoc ..
    have b0 : bget (w1 ++ [2, k, c1] ++ X2) (bsize w1) = 2 := by rw [es, bget_at (j := 0) (by rw [z1]; rfl)]; rfl
    have b1 : bget (w1 ++ [2, k, c1] ++ X2) (bsize w1 + 1) = k := by rw [es, bget_at (j := 1) (szA (by omega) (by decide))]; rfl
    have b2 : bget (w1 ++ [2, k, c1] ++ X2) (bsize w1 + 2) = c1 := by rw [es, bget_at (j := 2) (szA (by omega) (by decide))]; rfl
    have z0 : bsize w1 ≠ 0 := fun y => by rw [y] at z1; simp at z1; omega
    have ra : Rg (w1 ++ [2, k, c1] ++ X2) c1 (bsize w1) A.flatten := by rw [es]; exact Rg.app ⟨by omega, by omega, by rw [z1]; exact g6⟩ _
    generalize hW2 : w1 ++ [2, k, c1] ++ X2 = w2 at k2 k3 k5 k6 L2 b0 b1 b2 ra hne ⊢
    have z2 := szN (w := w2) (by omega)
    have rb : Rg w2 c2 (bsize w2) B.flatten := ⟨by omega, by omega, by rw [z2]; exact k6⟩
    have k3l := k3.len; have k3n := k3.num
    rw [List.length_reverse] at k3l k3n
    have q := t525_sound L2 hA hB ra rb t2.reverse 16777216 h2 k3 (by rw [List.length_reverse]; omega)
    rw [List.reverse_reverse] at q
    have eW : w2 = w ++ (X1 ++ [2, k, c1] ++ X2) := by rw [← hW2, ← hW]; simp
    rw [s_pair L2 n16 z0 b0, b1, b2] at hne ⊢
    generalize t525 16777216 w2 h2 c1 (bsize w1) c2 (bsize w2) = Q at q hne ⊢
    simp only [Option.map_some]
    have tk1 : ∀ j, Tks [tn j] := fun j => tks_cons.2 ⟨tk_tn j, tks_nil⟩
    cases hf2 : t2.findIdx? (· == (A, B)) with
    | some j =>
      rw [hf2] at q
      have q0 : ¬ (Q == 0) = true := by intro y; rw [beq_iff_eq.1 y] at q; simp at q
      rw [ite_eq_right q0, t527_eq q.1 (by have := q.2; rw [List.length_reverse] at this; omega)]
      refine ⟨⟨m2, X1 ++ [2, k, c1] ++ X2 ++ tn j, h2, bsize w2, i2, by rw [eW]; simp, ?_, ?_, k4, ?_, ?_, ki⟩, tk1 j, by simp, hr3, by omega, h16⟩
      · rw [← List.append_assoc, ← eW, List.length_append, tn_len]; have := q.2; rw [List.length_reverse] at this; omega
      · rw [← List.append_assoc, ← eW]; exact k3.app _ (by omega)
      · rw [← List.append_assoc, ← eW, List.length_append]; omega
      · rw [← List.append_assoc, ← eW, z2, slice_new (by rw [List.length_append])]; simp
    | none =>
      rw [hf2] at q
      have q : Q = 0 := q
      rw [q, ite_eq_left (by rfl)]
      have g0 : (if h2 == 0 then 1 else bget w2 (h2 + 1) + 1).toNat = t2.length + 1 := by
        by_cases y : (h2 == 0) = true
        · rw [ite_eq_left y] at k3n ⊢; rw [← k3n]; rfl
        · rw [ite_eq_right y] at k3n ⊢; rw [UInt64.toNat_add, k3n]; simp; omega
      generalize (if h2 == 0 then 1 else bget w2 (h2 + 1) + 1) = G at g0 ⊢
      rw [t527_eq g0 (by omega)]
      have g6' : (bsize w2 + 6).toNat = w2.length + 6 := szA (by omega) (by decide)
      have eW3 : w2 ++ [h2, G, c1, bsize w1, c2, bsize w2] ++ tn t2.length = w ++ (X1 ++ [2, k, c1] ++ X2 ++ [h2, G, c1, bsize w1, c2, bsize w2] ++ tn t2.length) := by rw [eW]; simp
      have at' : ∀ (j : Nat) (q : UInt64), q.toNat = j → j < 1000 → bget (w2 ++ [h2, G, c1, bsize w1, c2, bsize w2]) (bsize w2 + q) = ([h2, G, c1, bsize w1, c2, bsize w2] : W).getD j 0 := fun j q h1 h2 => bget_at (by rw [szA (by omega) (by omega), h1])
      have nr : RT (w2 ++ [h2, G, c1, bsize w1, c2, bsize w2]) (bsize w2) ((A, B) :: t2.reverse) := by
        refine ⟨fun y => ?_, ⟨by rw [z2]; simp, by simp; omega⟩, ?_, ?_, ?_, hA, hB, ?_, ?_⟩
        · have : 0 < w2.length := by rw [← hW2]; simp; try omega
          rw [y] at z2; simp at z2; omega
        · rw [at' 1 1 rfl (by decide), List.length_reverse]; exact g0
        · rw [at' 2 2 rfl (by decide), at' 3 3 rfl (by decide)]; exact ra.app _
        · rw [at' 4 4 rfl (by decide), at' 5 5 rfl (by decide)]; exact rb.app _
        · intro y; have := List.findIdx?_eq_none_iff.1 hf2 _ (List.mem_reverse.1 y); simp at this
        · rw [bget_at (j := 0) (by rw [z2]; rfl)]; exact k3.app _ (by omega)
      refine ⟨⟨m2, _, bsize w2, bsize w2 + 6, i2, by rw [eW3], ?_, ?_, k4, ?_, ?_, ki⟩, tk1 _, by simp, hr3, by omega, h16⟩
      · rw [← eW3, List.length_append, List.length_append, tn_len]; simp; omega
      · rw [← eW3, List.reverse_append]; exact nr.app _ (by simp; omega)
      · rw [← eW3, g6']; simp
      · rw [← eW3, g6', show w2.length + 6 = (w2 ++ [h2, G, c1, bsize w1, c2, bsize w2]).length by simp, slice_new (by rw [List.length_append])]; simp
end SmlSpec
