/- Nano/Lexer/BldSound6: the building stage against `BldSpec`, sixth part: the scans of a def's header. -/
import Nano.Lexer.BldSound5
namespace BldSpec
open C DsSpec FunSpec CtrSpec LstSpec
variable {t : Buf}

/-- whole tokens lead from i to e -/
inductive Path (t : Buf) : UInt64 → UInt64 → Prop
  | nil (i : UInt64) : Path t i i
  | step {i e : UInt64} (h1 : i.toNat < t.length) (h2 : t0 t i ≠ 0) (h : Path t (t0 t i) e) : Path t i e

theorem Path.le (L : t.length < 16777216) {i e : UInt64} (h : Path t i e) : i.toNat ≤ e.toNat := by
  induction h with
  | nil => exact Nat.le_refl _
  | step h1 h2 _ ih => have := (at_tok _ _ L h1 h2).lt; omega

theorem t140_path (L : t.length < 16777216) (c : UInt64) : ∀ (n : Nat) (i d : UInt64), t140 n t i c d ≠ 0 → Path t i (t140 n t i c d)
  | 0, _, _, h => absurd rfl h
  | n + 1, i, d, h => by
    simp only [t140] at h ⊢
    by_cases hl : i < bsize t
    case neg => rw [ite_eq_right hl]; exact .nil i
    rw [ite_eq_left hl] at h ⊢
    by_cases c0 : t0 t i = 0
    · rw [ite_eq_left (bT c0)] at h; exact absurd rfl h
    rw [ite_eq_right (bN c0)] at h ⊢
    by_cases x : (bget t i == 1) = true
    · rw [ite_eq_left x]; exact .nil i
    rw [ite_eq_right x] at h ⊢
    by_cases y : ((if (bget t i == c) = true then d else 1) == 0) = true
    · rw [ite_eq_left y]; exact .nil i
    rw [ite_eq_right y] at h ⊢
    exact .step ((lt_bsize L).1 hl) c0 (t140_path L c n _ _ h)

theorem slice_nil {i : Nat} : slice t i i = [] := by unfold slice; simp
theorem slice_ne {i e : Nat} (h : i < e) (h2 : e ≤ t.length) : slice t i e ≠ [] := by
  intro c; have := congrArg List.length c; rw [slice_len (Nat.le_of_lt h) h2] at this; simp at this; omega

/-- the first token of a slice -/
theorem slice_tok (L : t.length < 16777216) {i e : UInt64} (h1 : i.toNat < t.length) (h2 : t0 t i ≠ 0) (h : Path t (t0 t i) e) :
    splitTok (slice t i.toNat e.toNat) = some (slice t i.toNat (t0 t i).toNat, slice t (t0 t i).toNat e.toNat) := by
  have a := at_tok t i L h1 h2
  rw [slice_app (Nat.le_of_lt a.lt) (h.le L)]
  exact tok_loc a.sp _

theorem slice_hd {i e : UInt64} (h : i.toNat < e.toNat) (h2 : e.toNat ≤ t.length) : (slice t i.toNat e.toNat).head? = some (bget t i) := by
  rw [slice_head t _ _ h h2, BufL.bget_eq_getD]

/-- `upto` in a slice: `t140` finds the same place, or none before the end -/
theorem up_slice (L : t.length < 16777216) {c : UInt64} (c5 : c ≠ 5) (c14 : c ≠ 14) {i e : UInt64} (h : Path t i e) (he : e.toNat ≤ t.length) : ∀ (n f : Nat) (d : UInt64), t.length - i.toNat < n → e.toNat - i.toNat < f → d.toNat ≤ i.toNat →
    ∃ v, i.toNat ≤ v.toNat ∧ v.toNat ≤ e.toNat ∧ Path t v e ∧ upto c f (slice t i.toNat e.toNat) d.toNat = some (slice t i.toNat v.toNat, slice t v.toNat e.toNat) ∧
      (v ≠ e → t140 n t i c d = v) ∧ (v = e → t140 n t i c d = 0 ∨ e.toNat ≤ (t140 n t i c d).toNat) := by
  induction h with
  | nil i =>
    intro n f d h1 h2 h3
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    refine ⟨i, Nat.le_refl _, Nat.le_refl _, .nil i, by simp [slice_nil, upto], fun c => absurd rfl c, fun _ => ?_⟩
    by_cases x : t140 n t i c d = 0
    · exact .inl x
    · exact .inr ((t140_path L c n i d x).le L)
  | @step i e g1 g2 h ih =>
    intro n f d h1 h2 h3
    have a := at_tok t i L g1 g2
    have al := a.lt; have ah := h.le L
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have ie : i ≠ e := by rintro rfl; omega
    simp only [t140]
    rw [ite_eq_left ((lt_bsize L).2 g1), ite_eq_right (bN g2)]
    have ne := slice_ne (t := t) (i := i.toNat) (e := e.toNat) (by omega) he
    have ST := slice_tok L g1 g2 h
    have U : upto c (f + 1) (slice t i.toNat e.toNat) d.toNat = (if slice t i.toNat (t0 t i).toNat = [1] ∨ (slice t i.toNat (t0 t i).toNat = [c] ∧ d.toNat = 0) then some ([], slice t i.toNat e.toNat)
        else (upto c f (slice t (t0 t i).toNat e.toNat) (if slice t i.toNat (t0 t i).toNat = [6] then d.toNat + 1 else if slice t i.toNat (t0 t i).toNat = [7] then d.toNat - 1 else d.toNat)).map fun (w, r') => (slice t i.toNat (t0 t i).toNat ++ w, r')) := by
      cases hs : slice t i.toNat e.toNat with
      | nil => exact absurd hs ne
      | cons x l => rw [hs] at ST; simp only [upto, ST, Option.bind_some]
    rw [U]
    simp only [a.one 1 (by decide) (by decide), a.one c c5 c14, a.one 6 (by decide) (by decide), a.one 7 (by decide) (by decide)]
    have here : ∃ v, i.toNat ≤ v.toNat ∧ v.toNat ≤ e.toNat ∧ Path t v e ∧ some ([], slice t i.toNat e.toNat) = some (slice t i.toNat v.toNat, slice t v.toNat e.toNat) ∧
        (v ≠ e → i = v) ∧ (v = e → i = 0 ∨ e.toNat ≤ i.toNat) :=
      ⟨i, Nat.le_refl _, by omega, .step g1 g2 h, by rw [slice_nil], fun _ => rfl, fun c => absurd c ie⟩
    by_cases k1 : bget t i = 1
    · rw [ite_eq_left (bT k1), ite_eq_left (.inl k1)]; exact here
    rw [ite_eq_right (bN k1)]
    by_cases kc : bget t i = c ∧ d = 0
    · obtain ⟨k, rfl⟩ := kc
      have x : ((if (bget t i == c) = true then (0 : UInt64) else 1) == 0) = true := by rw [ite_eq_left (bT k)]; rfl
      rw [ite_eq_left x, ite_eq_left (show bget t i = 1 ∨ bget t i = c ∧ (0 : UInt64).toNat = 0 from .inr ⟨k, rfl⟩)]; exact here
    rw [ite_eq_right (show ¬ ((if (bget t i == c) = true then d else 1) == 0) = true by
      by_cases k : bget t i = c
      · rw [ite_eq_left (bT k)]; exact bN fun e => kc ⟨k, e⟩
      · rw [ite_eq_right (bN k)]; decide), ite_eq_right (by
      rintro (x | ⟨x, y⟩); exact k1 x; exact kc ⟨x, UInt64.toNat_inj.1 y⟩)]
    obtain ⟨v, v1, v2, v3, v4, v5, v6⟩ := ih he n f (if (bget t i == 6) = true then d + 1 else if (bget t i == 7) = true then (if (d == 0) = true then 0 else d - 1) else d) (by omega) (by omega)
      (by rw [dep (by omega)]; repeat' split
          all_goals omega)
    rw [dep (by omega)] at v4
    rw [v4]
    refine ⟨v, by omega, v2, v3, ?_, v5, v6⟩
    rw [Option.map_some, ← slice_app (by omega) v1]

/-- **`t417` is `inp`** -/
theorem t417_eq (L : t.length < 16777216) {i e : UInt64} (h : Path t i e) (he : e.toNat ≤ t.length) : ∀ (n f : Nat), 0 < i.toNat → e.toNat - i.toNat < n → e.toNat - i.toNat < f →
    (t417 n t i e = 0 ∧ inp f (slice t i.toNat e.toNat) = []) ∨
    (i.toNat ≤ (t417 n t i e).toNat ∧ (t417 n t i e).toNat < (t0 t (t417 n t i e)).toNat ∧ (t0 t (t417 n t i e)).toNat ≤ e.toNat ∧ t417 n t i e ≠ 0 ∧ inp f (slice t i.toNat e.toNat) = slice t (t417 n t i e).toNat (t0 t (t417 n t i e)).toNat) := by
  induction h with
  | nil i =>
    intro n f h0 h1 h2
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    left; simp only [t417]
    rw [ite_eq_right (fun c => by have := UInt64.lt_iff_toNat_lt.1 c; omega)]
    exact ⟨rfl, by simp [slice_nil, inp, splitTok]⟩
  | @step i e g1 g2 h ih =>
    intro n f h0 h1 h2
    have a := at_tok t i L g1 g2
    have al := a.lt; have ah := h.le L
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have IH := ih he n f (by omega) (by omega) (by omega)
    simp only [t417, inp]
    rw [ite_eq_left (UInt64.lt_iff_toNat_lt.2 (by omega)), ite_eq_right (bN g2), slice_tok L g1 g2 h]
    dsimp only
    rw [a.hd]
    generalize hj : t0 t i = j at *
    have IH' : (t417 n t j e = 0 ∧ inp f (slice t j.toNat e.toNat) = []) ∨
      (i.toNat ≤ (t417 n t j e).toNat ∧ (t417 n t j e).toNat < (t0 t (t417 n t j e)).toNat ∧ (t0 t (t417 n t j e)).toNat ≤ e.toNat ∧ t417 n t j e ≠ 0 ∧ inp f (slice t j.toNat e.toNat) = slice t (t417 n t j e).toNat (t0 t (t417 n t j e)).toNat) := by
      rcases IH with x | ⟨x1, x2⟩
      · exact .inl x
      · exact .inr ⟨by omega, x2⟩
    -- the words behind the token
    have W : ∀ k : Nat, j.toNat + k ≤ e.toNat → (slice t j.toNat e.toNat).take k = slice t j.toNat (j.toNat + k) := by
      intro k hk; unfold slice; rw [List.take_take]; congr 1; omega
    have w1 : ∀ m : Nat, m + 1 ≤ t.length → slice t m (m + 1) = [t.getD m 0] := by
      intro m hm; rw [slice_cons (by omega) hm, slice_nil]
    have e1 : (j + 1).toNat = j.toNat + 1 := add1 (by omega)
    have e2 : (j + 2).toNat = j.toNat + 2 := addU (k := 2) (by omega) (by decide)
    have short : ∀ k : Nat, e.toNat < j.toNat + k → ((slice t j.toNat e.toNat).take k).length < k := by
      intro k hk; rw [List.length_take, slice_len ah he]; omega
    have T2 : (slice t j.toNat e.toNat).take 2 = [8, 4] ↔ (j + 1 < e ∧ bget t j = 8 ∧ bget t (j + 1) = 4) := by
      rw [UInt64.lt_iff_toNat_lt, e1]
      by_cases k : j.toNat + 2 ≤ e.toNat
      · rw [W 2 k, slice_app (t := t) (i := j.toNat) (j := j.toNat + 1) (k := j.toNat + 2) (by omega) (by omega), w1 _ (by omega), w1 _ (by omega), BufL.bget_eq_getD, BufL.bget_eq_getD, e1]
        simp; omega
      · constructor
        · intro c; have := short 2 (by omega); rw [c] at this; simp at this
        · rintro ⟨c, -⟩; omega
    have T3 : (slice t j.toNat e.toNat).take 3 = [8, 37, 38] ↔ (j + 2 < e ∧ bget t j = 8 ∧ bget t (j + 1) = 37 ∧ bget t (j + 2) = 38) := by
      rw [UInt64.lt_iff_toNat_lt, e2]
      by_cases k : j.toNat + 3 ≤ e.toNat
      · rw [W 3 k, slice_app (t := t) (i := j.toNat) (j := j.toNat + 1) (k := j.toNat + 3) (by omega) (by omega), slice_app (t := t) (i := j.toNat + 1) (j := j.toNat + 2) (k := j.toNat + 3) (by omega) (by omega), w1 _ (by omega), w1 _ (by omega),
          w1 _ (by omega), BufL.bget_eq_getD, BufL.bget_eq_getD, BufL.bget_eq_getD, e1, e2]
        simp; omega
      · constructor
        · intro c; have := short 3 (by omega); rw [c] at this; simp at this
        · rintro ⟨c, -⟩; omega
    simp only [T2, T3, Option.some.injEq]
    by_cases k14 : bget t i = 14
    case neg =>
      rw [ite_eq_right (bN k14), ite_eq_right (by decide), ite_eq_right (fun c => k14 c.1), ite_eq_right (fun c => k14 c.1)]; exact IH'
    rw [ite_eq_left (bT k14)]
    by_cases l1 : j + 1 < e
    case neg =>
      rw [ite_eq_right l1, ite_eq_right (by decide), ite_eq_right (fun c => l1 (UInt64.lt_iff_toNat_lt.2 (by have := UInt64.lt_iff_toNat_lt.1 c.2.1; omega))), ite_eq_right (fun c => l1 c.2.1)]; exact IH'
    rw [ite_eq_left l1]
    by_cases k8 : bget t j = 8
    case neg => rw [ite_eq_right (bN k8), ite_eq_right (fun c => k8 c.2.2.1), ite_eq_right (fun c => k8 c.2.2.1)]; exact IH'
    rw [ite_eq_left (bT k8)]
    by_cases k4 : bget t (j + 1) = 4
    · rw [ite_eq_left (bT k4), ite_eq_right (by rintro ⟨-, -, -, c, -⟩; rw [k4] at c; exact absurd c (by decide)), ite_eq_left ⟨k14, l1, k8, k4⟩]; exact .inl ⟨rfl, rfl⟩
    rw [ite_eq_right (bN k4)]
    by_cases C3 : bget t (j + 1) = 37 ∧ j + 2 < e ∧ bget t (j + 2) = 38
    · obtain ⟨x1, x2, x3⟩ := C3
      rw [ite_eq_left (by rw [ite_eq_left (bT x1), ite_eq_left x2]; exact bT x3), ite_eq_left ⟨k14, x2, k8, x1, x3⟩, hj]
      exact .inr ⟨Nat.le_refl _, al, ah, fun c => by rw [c] at h0; simp at h0, rfl⟩
    · rw [ite_eq_right (show ¬ ((if (bget t (j + 1) == 37) = true then (if j + 2 < e then bget t (j + 2) else 0) else 0) == 38) = true by
        by_cases x1 : bget t (j + 1) = 37
        · rw [ite_eq_left (bT x1)]
          by_cases x2 : j + 2 < e
          · rw [ite_eq_left x2]; exact bN (fun x3 => C3 ⟨x1, x2, x3⟩)
          · rw [ite_eq_right x2]; decide
        · rw [ite_eq_right (bN x1)]; decide), ite_eq_right (fun c => C3 ⟨c.2.2.2.1, c.2.1, c.2.2.2.2⟩), ite_eq_right (fun c => k4 c.2.2.2)]; exact IH'

/-- **`t418` is `bare`** -/
theorem t418_eq (L : t.length < 16777216) {x y : UInt64} {w : W} (hw : (w = [] ∧ ¬ x < y) ∨ (x.toNat < y.toNat ∧ y.toNat ≤ t.length ∧ w = slice t x.toNat y.toNat)) : ∀ (n f : Nat) (p i : UInt64), t.length - i.toNat < n → t.length - i.toNat < f → i.toNat ≤ t.length →
    (t418 n t x y p i == 1) = bare w f p (t.drop i.toNat)
  | 0, _, _, _, h, _, _ => by omega
  | _, 0, _, _, _, h, _ => by omega
  | n + 1, f + 1, p, i, h1, h2, h3 => by
    simp only [t418, bare]
    rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, -, a1, a2, A, a, sp, sA⟩
    · rw [ite_eq_left (bT c0), sn]; rfl
    rw [ite_eq_right (bN c0), sp]
    dsimp only
    have ei := add1 (p := i) (by omega)
    have lA : A.length = (t147 t i).toNat - i.toNat := by rw [← sA, slice_len (Nat.le_of_lt a1) a2]
    have hD : A.headD 0 = bget t i := by have := a.hd; cases A with | nil => cases this | cons x l => simpa using this
    have np : (if (t147 t i == i + 1) = true then bget t i else 0) = (if A.length = 1 then A.headD 0 else 0) := by
      rw [hD]
      by_cases c : t147 t i = i + 1
      · rw [ite_eq_left (bT c), ite_eq_left (by rw [lA, c]; omega)]
      · rw [ite_eq_right (bN c), ite_eq_right (fun h => c (UInt64.toNat_inj.1 (by omega)))]
    rw [← np]
    have IH := t418_eq L hw n f (if (t147 t i == i + 1) = true then bget t i else 0) (t147 t i) (by omega) (by omega) a2
    rw [← IH]
    have P5 : ((if (p == 9) = true then k1 else if (p == 33) = true then 1 else if (p == 34) = true then 1 else if (p == 19) = true then 1 else if (p == 13) = true then 1 else 0) == 1) = ([9, 33, 34, 19, 13] : W).contains p := by
      by_cases q1 : p = 9
      · subst q1; rfl
      by_cases q2 : p = 33
      · subst q2; rfl
      by_cases q3 : p = 34
      · subst q3; rfl
      by_cases q4 : p = 19
      · subst q4; rfl
      by_cases q5 : p = 13
      · subst q5; rfl
      simp [q1, q2, q3, q4, q5]
    have R5 : ((if (t147 t i == bsize t) = true then 1 else if (bget t (t147 t i) == 34) = true then 1 else if (bget t (t147 t i) == 18) = true then 1 else if (bget t (t147 t i) == 13) = true then 1 else 0 : Nat) == 1) =
        (t.drop (t147 t i).toNat == [] || ([34, 18, 13] : W).contains ((t.drop (t147 t i).toNat).headD 0)) := by
      by_cases c : (t147 t i).toNat = t.length
      · have : t147 t i = bsize t := UInt64.toNat_inj.1 (by rw [bsize_toNat L]; exact c)
        rw [ite_eq_left (bT this), List.drop_eq_nil_of_le (by omega)]; rfl
      · have n1 : t147 t i ≠ bsize t := fun x => c (by rw [x, bsize_toNat L])
        rw [ite_eq_right (bN n1), head_bget t _ (by omega)]
        by_cases q1 : bget t (t147 t i) = 34
        · rw [q1]; rfl
        by_cases q2 : bget t (t147 t i) = 18
        · rw [q2]; rfl
        by_cases q3 : bget t (t147 t i) = 13
        · rw [q3]; rfl
        simp [q1, q2, q3]
    have X5 : (w != [] && A == w) = ((x < y : Bool) && (t150 t i (t147 t i) x y == 1)) := by
      rcases hw with ⟨rfl, q⟩ | ⟨q1, q2, rfl⟩
      · simp [q]
      · rw [decide_eq_true (UInt64.lt_iff_toNat_lt.2 q1), Bool.true_and, show (slice t x.toNat y.toNat != []) = true by simpa using slice_ne q1 q2, Bool.true_and, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, t150_eq t _ _ _ _ L (by omega) a2 (by omega) q2, sA]
    rw [show (w != [] && A == w && ([9, 33, 34, 19, 13] : W).contains p && (t.drop (t147 t i).toNat == [] || ([34, 18, 13] : W).contains ((t.drop (t147 t i).toNat).headD 0))) =
      ((x < y : Bool) && (t150 t i (t147 t i) x y == 1) && ([9, 33, 34, 19, 13] : W).contains p && (t.drop (t147 t i).toNat == [] || ([34, 18, 13] : W).contains ((t.drop (t147 t i).toNat).headD 0))) by rw [X5]]
    rw [← P5, ← R5]
    generalize ((if (p == 9) = true then k1 else if (p == 33) = true then 1 else if (p == 34) = true then 1 else if (p == 19) = true then 1 else if (p == 13) = true then 1 else 0) == 1) = b1
    generalize (if (t147 t i == bsize t) = true then 1 else if (bget t (t147 t i) == 34) = true then 1 else if (bget t (t147 t i) == 18) = true then 1 else if (bget t (t147 t i) == 13) = true then 1 else 0 : Nat) = b2
    by_cases l : x < y <;> cases b1 <;> cases hb : (t150 t i (t147 t i) x y == 1) <;> cases hc : (b2 == 1) <;> simp [l, hb, hc]

/-- **`t420` is `isL`** -/
theorem t420_eq (L : t.length < 16777216) {a b : UInt64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ t.length) : (t420 t a b == 1) = isL (slice t a.toNat b.toNat) := by
  unfold t420 isL
  have w1 : ∀ m : Nat, m + 1 ≤ t.length → slice t m (m + 1) = [t.getD m 0] := by intro m hm; rw [slice_cons (by omega) hm, slice_nil]
  have e1 : (a + 1).toNat = a.toNat + 1 := add1 (by omega)
  have e2 : (a + 2).toNat = a.toNat + 2 := addU (k := 2) (by omega) (by decide)
  have len := slice_len (t := t) h1 h2
  by_cases c2 : b = a + 2
  · subst c2
    rw [ite_eq_left (beq_self_eq_true _), e2, slice_app (t := t) (i := a.toNat) (j := a.toNat + 1) (k := a.toNat + 2) (by omega) (by omega), w1 _ (by omega), w1 _ (by omega), BufL.bget_eq_getD, BufL.bget_eq_getD, e1]
    by_cases x : t.getD a.toNat 0 = 37 <;> by_cases y : t.getD (a.toNat + 1) 0 = 38 <;> simp_all
  rw [ite_eq_right (bN c2)]
  by_cases c1 : b = a + 1
  · subst c1
    rw [ite_eq_left (beq_self_eq_true _), e1, w1 _ (by omega), BufL.bget_eq_getD]
    by_cases x : t.getD a.toNat 0 = 4 <;> simp_all
  rw [ite_eq_right (bN c1)]
  have n2 : b.toNat ≠ a.toNat + 2 := fun x => c2 (UInt64.toNat_inj.1 (by omega))
  have n1 : b.toNat ≠ a.toNat + 1 := fun x => c1 (UInt64.toNat_inj.1 (by omega))
  symm; rw [show ((0 : UInt64) == 1) = false from rfl, Bool.or_eq_false_iff]
  constructor <;> rw [beq_eq_false_iff_ne] <;> intro x <;> rw [x] at len <;> simp at len <;> omega

/-- **`t419` is `last`** -/
theorem t419_eq (L : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) : ∀ (n f : Nat) (i a : UInt64), 0 < i.toNat → Path t i e → e.toNat - i.toNat < n → e.toNat - i.toNat < f → a.toNat ≤ e.toNat →
    last f (slice t i.toNat e.toNat) (slice t a.toNat e.toNat) = slice t (t419 n t i e a).toNat e.toNat ∧ (t419 n t i e a).toNat ≤ e.toNat ∧ (t419 n t i e a = a ∨ i.toNat < (t419 n t i e a).toNat)
  | 0, _, _, _, _, _, h, _, _ => by omega
  | _, 0, _, _, _, _, _, h, _ => by omega
  | n + 1, f + 1, i, a, hi0, hp, h1, h2, h3 => by
    simp only [t419, last]
    have hl := hp.le L
    obtain ⟨v, v1, v2, v3, v4, v5, v6⟩ := up_slice L (c := 17) (by decide) (by decide) hp he 16777216 ((slice t i.toNat e.toNat).length + 1) 0 (by omega) (by rw [slice_len hl he]; omega) (by simp)
    rw [show (0 : UInt64).toNat = 0 from rfl] at v4
    rw [v4]
    have stop : ¬ (v ≠ e ∧ bget t v = 17) → ((if (t140 16777216 t i 17 0 == 0) = true then 0 else if t140 16777216 t i 17 0 < e then bget t (t140 16777216 t i 17 0) else 0) == 17) = false ∧
        ∀ r : W, slice t v.toNat e.toNat ≠ 17 :: r := by
      intro c
      by_cases ve : v = e
      · subst ve
        constructor
        · rcases v6 rfl with x | x
          · rw [x]; rfl
          · rw [show (if t140 16777216 t i 17 0 < v then bget t (t140 16777216 t i 17 0) else 0) = 0 from ite_eq_right (fun c => by have := UInt64.lt_iff_toNat_lt.1 c; omega)]; split <;> rfl
        · intro r q; rw [slice_nil] at q; cases q
      · have lt : v.toNat < e.toNat := Nat.lt_of_le_of_ne v2 (fun c => ve (UInt64.toNat_inj.1 c))
        have b17 : bget t v ≠ 17 := fun x => c ⟨ve, x⟩
        constructor
        · rw [v5 ve]; split
          · rfl
          · rw [ite_eq_left (UInt64.lt_iff_toNat_lt.2 lt)]; exact bF b17
        · intro r q; have hd := slice_hd lt he; rw [q] at hd; injection hd with hd; exact b17 hd.symm
    by_cases c : v ≠ e ∧ bget t v = 17
    · obtain ⟨ve, b17⟩ := c
      have lt : v.toNat < e.toNat := Nat.lt_of_le_of_ne v2 (fun c => ve (UInt64.toNat_inj.1 c))
      have e1 : (v + 1).toNat = v.toNat + 1 := add1 (by omega)
      have v0 : v ≠ 0 := by rintro rfl; simp at v1; omega
      rw [v5 ve, ite_eq_left (by rw [ite_eq_right (bN v0), ite_eq_left (UInt64.lt_iff_toNat_lt.2 lt)]; exact bT b17)]
      have hs : slice t v.toNat e.toNat = 17 :: slice t (v + 1).toNat e.toNat := by rw [slice_cons lt he, ← BufL.bget_eq_getD, b17, e1]
      rw [hs]
      have p1 : Path t (v + 1) e := by
        cases v3 with
        | nil => exact absurd rfl ve
        | step g1 g2 h => rwa [show t0 t v = v + 1 by unfold t0; rw [b17]; rfl] at h
      obtain ⟨I1, I2, I3⟩ := t419_eq L he n f (v + 1) (v + 1) (by omega) p1 (by omega) (by omega) (by omega)
      refine ⟨I1, I2, .inr ?_⟩
      rcases I3 with x | x
      · rw [x]; omega
      · omega
    · obtain ⟨s1, s2⟩ := stop c
      rw [ite_eq_right (by rw [s1]; decide)]
      split
      · rename_i q; injection q with q; injection q with _ q; exact absurd q (s2 _)
      · exact ⟨rfl, h3, .inl rfl⟩

end BldSpec
