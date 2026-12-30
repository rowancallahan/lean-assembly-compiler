/- Nano/Lexer/LstSound1: the list stage (`C.t279` to `C.t309`, Nano/Lexer/Dsg.lean) against `LstSpec`, first part: names at a place, arguments skipped, the table of the defs over a list, and
the words of an arm (`t289_sound`). -/
import Nano.Lexer.CtrSound
import Nano.Lexer.PrjSound
import Nano.Lexer.LstSpec
namespace LstSpec
open C DsSpec FunSpec CtrSpec
variable {t : Buf}

theorem t280_eq (k : UInt64) (o : Buf) : t280 k o = o ++ [14, 1, 37, 1, k, 0] := by simp [t280, bpush]
theorem t281_eq (k : UInt64) (o : Buf) : t281 k o = o ++ [5, k, 0, 0, 0, 0, 0, 0, 0] := by simp [t281, bpush]

/-! ### prefixes -/

theorem pfx_app : ∀ (P Q L : W), (P ++ Q).isPrefixOf L = (P.isPrefixOf L && Q.isPrefixOf (L.drop P.length))
  | [], Q, L => by simp
  | p :: P, Q, [] => by simp
  | p :: P, Q, l :: L => by simp only [List.cons_append, List.isPrefixOf, List.length_cons, List.drop_succ_cons, pfx_app P Q L, Bool.and_assoc]

theorem pfx_ne {a b : UInt64} (h : a ≠ b) (P L : W) : (a :: P).isPrefixOf (b :: L) = false := by
  have : (a == b) = false := by simpa using h
  simp only [List.isPrefixOf, this, Bool.false_and]

/-- `t17`: the words `[a, e)` stand at `b` -/
theorem t17_pfx (L : t.length < 16777216) {a e b : UInt64} (hae : a.toNat ≤ e.toNat) (he : e.toNat ≤ t.length) (hb : b.toNat ≤ t.length) :
    (t17 16777216 t a e b == 1) = (slice t a.toNat e.toNat).isPrefixOf (t.drop b.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, List.isPrefixOf_iff_prefix]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := t17_eq _ t a e b L hae he hb h
    rw [h2]; exact List.take_prefix _ _
  · intro h
    have hl := h.length_le
    rw [slice_len hae he, List.length_drop] at hl
    refine t17_one _ t a e b L hae he (by omega) (by omega) ?_
    rw [List.prefix_iff_eq_take, slice_len hae he] at h
    rw [h]; unfold slice; congr 1; omega

/-- the range `[x, y)` of a name `w`, or none -/
def Rng (t : Buf) (x y : UInt64) (w : W) : Prop :=
  (x = 0 ∧ y = 0 ∧ w = []) ∨ (x.toNat < y.toNat ∧ y.toNat ≤ t.length ∧ w = slice t x.toNat y.toNat)

theorem rng_none : Rng t 0 0 [] := .inl ⟨rfl, rfl, rfl⟩

theorem t282_eq (L : t.length < 16777216) {x y : UInt64} {w : W} (h : Rng t x y w) : (t282 t x y == 1) = (w != [] && w != WILD) := by
  unfold t282
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨h1, h2, rfl⟩
  · rfl
  · rw [ite_eq_left (UInt64.lt_iff_toNat_lt.2 h1), t4_eq t x y L h1 h2]
    have : slice t x.toNat y.toNat ≠ [] := fun e => by have := congrArg List.length e; rw [slice_len (by omega) h2] at this; simp at this; omega
    have e : (slice t x.toNat y.toNat != []) = true := by simpa using this
    rw [e, Bool.true_and]
    by_cases k : slice t x.toNat y.toNat = WILD
    · rw [ite_eq_left k, k]; rfl
    · rw [ite_eq_right k]; simpa using k

/-- the words of a name but its last one at `i`, and where they end -/
theorem stem (L : t.length < 16777216) {x y i : UInt64} (h1 : x.toNat < y.toNat) (h2 : y.toNat ≤ t.length) (hi : i.toNat ≤ t.length) :
    (t17 16777216 t x (y - 1) i == 1) = (slice t x.toNat y.toNat).dropLast.isPrefixOf (t.drop i.toNat) ∧
    ((t17 16777216 t x (y - 1) i == 1) = true → (i + (y - 1 - x)).toNat = i.toNat + ((slice t x.toNat y.toNat).length - 1) ∧ (i + (y - 1 - x)).toNat ≤ t.length) := by
  have e1 : (y - 1).toNat = y.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))
  have e2 : (y - 1 - x).toNat = y.toNat - 1 - x.toNat := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), e1]
  constructor
  · rw [t17_pfx L (by omega) (by omega) hi, e1, slice_dropLast h1 h2]
  · intro h
    obtain ⟨h3, -⟩ := t17_eq _ t x (y - 1) i L (by omega) (by omega) hi (by simpa using h)
    rw [slice_len (by omega) h2, addU (by omega) (by omega), e2]
    omega

theorem t283_eq (L : t.length < 16777216) {x y i : UInt64} {w : W} (h : Rng t x y w) (hi : i.toNat ≤ t.length) : (t283 t x y i == 1) = hid w (t.drop i.toNat) := by
  have h0 := t282_eq L h
  unfold t283 hid
  rw [← h0]
  by_cases k : t282 t x y = 1
  case neg =>
    have : (t282 t x y == 1) = false := by simpa using k
    rw [this]; rfl
  have k' : (t282 t x y == 1) = true := by simpa using k
  rw [k', ite_eq_left rfl, Bool.true_and]
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨h1, h2, rfl⟩
  · exact absurd (show (0 : UInt64) = 1 from k) (by decide)
  obtain ⟨s1, s2⟩ := stem L h1 h2 hi
  rw [← s1]
  by_cases k1 : (t17 16777216 t x (y - 1) i == 1) = true
  case neg => rw [ite_eq_right k1, Bool.eq_false_iff.2 k1]; rfl
  obtain ⟨s3, s4⟩ := s2 k1
  rw [ite_eq_left k1, k1, Bool.true_and]
  have hn : 1 ≤ (slice t x.toNat y.toNat).length := by rw [slice_len (by omega) h2]; omega
  generalize hz : i + (y - 1 - x) = z at *
  have d1 : (t.drop i.toNat).drop ((slice t x.toNat y.toNat).length - 1) = t.drop z.toNat := by rw [List.drop_drop, s3]
  have d2 : (t.drop i.toNat).drop (slice t x.toNat y.toNat).length = t.drop (z + 1).toNat := by rw [List.drop_drop, add1 (by omega), s3]; congr 1; omega
  rw [d1, d2]
  dsimp only
  by_cases hl : z.toNat < t.length
  · rw [ite_eq_left ((lt_bsize L).2 hl), head_bget t z hl]
    by_cases b0 : bget t z = 0
    · simp [b0]
    · have n : ((t.drop (z + 1).toNat).head? == some 46) = (bget t (z + 1) == 46) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact head_drop t (z + 1) 46 (by decide)
      rw [n]
      by_cases b1 : bget t (z + 1) = 46 <;> simp [b0, b1]
  · rw [ite_eq_right (fun c => hl ((lt_bsize L).1 c)), List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by rw [add1 (by omega)]; omega)]; rfl

/-- the words of `n` characters packed in `a`, and the 0 that ends a name -/
def chars : Nat → UInt64 → W | 0, _ => [0] | n + 1, a => 1 :: (a &&& 255) :: chars n (a >>> 8)

theorem t284_eq (L : t.length < 16777216) : ∀ (n : Nat) (i a : UInt64), i.toNat ≤ t.length → (t284 n t i a == 1) = (chars n a).isPrefixOf (t.drop i.toNat)
  | 0, i, a, hi => by
    simp only [t284, chars]
    by_cases hl : i.toNat < t.length
    · rw [ite_eq_left ((lt_bsize L).2 hl), head_bget t i hl]
      by_cases h : bget t i = 0
      · simp [h]
      · rw [ite_eq_right (bN h), pfx_ne (Ne.symm h)]; rfl
    · rw [ite_eq_right (fun c => hl ((lt_bsize L).1 c)), List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, a, hi => by
    simp only [t284, chars]
    by_cases h1 : bget t i = 1
    case neg =>
      rw [ite_eq_right (bN h1)]
      by_cases hl : i.toNat < t.length
      · rw [head_bget t i hl, pfx_ne (Ne.symm h1)]; rfl
      · rw [List.drop_eq_nil_of_le (by omega)]; rfl
    have hl : i.toNat < t.length := lt_of_hd (by decide) h1
    have e1 := add1 (p := i) (by omega)
    have e2 := add2 (p := i) (by omega)
    rw [ite_eq_left (bT h1), head_bget t i hl, h1, ← e1]
    by_cases hl' : (i + 1).toNat < t.length
    case neg =>
      rw [List.drop_eq_nil_of_le (as := t) (i := (i + 1).toNat) (by omega)]
      simp only [List.isPrefixOf, beq_self_eq_true, Bool.true_and]
      split
      · have := t284_eq L n (i + 2) (a >>> 8)
        cases n with
        | zero => simp only [t284]; rw [ite_eq_right (fun c => by have := (lt_bsize L).1 c; omega)]; rfl
        | succ n => simp only [t284]; rw [bget_end (by omega), ite_eq_right (by decide)]; rfl
      · rfl
    rw [head_bget t (i + 1) hl', show (i + 1).toNat + 1 = (i + 2).toNat by omega]
    simp only [List.isPrefixOf, beq_self_eq_true, Bool.true_and]
    by_cases h2 : bget t (i + 1) = a &&& 255
    · rw [ite_eq_left (bT h2), t284_eq L n (i + 2) _ (by omega), h2]; simp
    · rw [ite_eq_right (bN h2)]
      have : (a &&& 255 == bget t (i + 1)) = false := by simpa using Ne.symm h2
      rw [this]; rfl

theorem t285_eq (L : t.length < 16777216) {x y i : UInt64} {w : W} (h : Rng t x y w) (hi : i.toNat ≤ t.length) : (t285 t x y i == 1) = toU w (t.drop i.toNat) := by
  have h0 := t282_eq L h
  unfold t285 toU
  rw [← h0]
  by_cases k : t282 t x y = 1
  case neg =>
    have : (t282 t x y == 1) = false := by simpa using k
    rw [this]; rfl
  have k' : (t282 t x y == 1) = true := by simpa using k
  rw [k', ite_eq_left rfl, Bool.true_and, pfx_app]
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨h1, h2, rfl⟩
  · exact absurd (show (0 : UInt64) = 1 from k) (by decide)
  obtain ⟨s1, s2⟩ := stem L h1 h2 hi
  rw [← s1]
  by_cases k1 : (t17 16777216 t x (y - 1) i == 1) = true
  case neg => rw [ite_eq_right k1, Bool.eq_false_iff.2 k1]; rfl
  obtain ⟨s3, s4⟩ := s2 k1
  rw [ite_eq_left k1, k1, Bool.true_and, List.length_dropLast, List.drop_drop, ← s3]
  generalize i + (y - 1 - x) = z at *
  dsimp only
  have hc : ([1, 46, 1, 116, 1, 111, 1, 85, 1, 73, 1, 110, 1, 116, 1, 54, 1, 52, 0] : W) = 1 :: 46 :: chars 8 3762322555740188532 := by decide
  rw [hc]
  by_cases b1 : bget t z = 1
  case neg =>
    rw [ite_eq_right (bN b1), ite_eq_right (by decide)]
    by_cases hl : z.toNat < t.length
    · rw [head_bget t z hl, pfx_ne (Ne.symm b1)]; rfl
    · rw [List.drop_eq_nil_of_le (by omega)]; rfl
  have hl : z.toNat < t.length := lt_of_hd (by decide) b1
  have e1 := add1 (p := z) (by omega)
  have e2 := add2 (p := z) (by omega)
  rw [ite_eq_left (bT b1), head_bget t z hl, b1, ← e1]
  by_cases b2 : bget t (z + 1) = 46
  · have hl' : (z + 1).toNat < t.length := lt_of_hd (by decide) b2
    rw [ite_eq_left (bT b2), t284_eq L 8 (z + 2) _ (by omega), head_bget t (z + 1) hl', b2, show (z + 1).toNat + 1 = (z + 2).toNat by omega]; simp
  · rw [ite_eq_right (bN b2)]
    by_cases hl' : (z + 1).toNat < t.length
    · rw [head_bget t (z + 1) hl']; simp only [List.isPrefixOf, beq_eq_false_iff_ne.2 (Ne.symm b2), Bool.false_and, Bool.and_false]; rfl
    · rw [List.drop_eq_nil_of_le (as := t) (i := (z + 1).toNat) (by omega)]; rfl

/-! ### arguments skipped (t286) -/

theorem t286_sound (L : t.length < 16777216) : ∀ (n : Nat) (i j : UInt64), i.toNat ≤ t.length → t286 n t i j ≠ 0 →
    (t286 n t i j).toNat ≤ t.length ∧ skip j.toNat (t.drop i.toNat) = some (t.drop (t286 n t i j).toNat)
  | 0, _, _, _, h => absurd rfl h
  | n + 1, i, j, hi, h => by
    simp only [t286] at h ⊢
    by_cases j0 : j = 0
    · subst j0; rw [ite_eq_left (by rfl)]; exact ⟨hi, rfl⟩
    rw [ite_eq_right (bN j0)] at h ⊢
    have hj : (j - 1).toNat + 1 = j.toNat := by
      have : j.toNat ≠ 0 := fun e => j0 (UInt64.toNat_inj.1 e)
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp; omega
    by_cases hlt : i < bsize t
    case neg => rw [ite_eq_right hlt] at h; exact absurd rfl h
    have hl := (lt_bsize L).1 hlt
    rw [ite_eq_left hlt] at h ⊢
    have c1 : t0 t i ≠ 0 := by intro e; rw [ite_eq_left (bT e)] at h; exact h rfl
    rw [ite_eq_right (bN c1)] at h ⊢
    have a := at_tok t i L hl c1
    have a2 := a.le
    rw [← hj]
    simp only [skip, a.sp, Option.bind_some, a.one 6 (by decide) (by decide), a.one 30 (by decide) (by decide), a.one 43 (by decide) (by decide), a.hd, Option.some.injEq]
    have c2 : ((if (bget t i == 14) = true then k1 else if (bget t i == 5) = true then 1 else if (bget t i == 43) = true then 1 else 0) == 1) = true ↔
        (bget t i = 14 ∨ bget t i = 5 ∨ bget t i = 43) := by
      simp only [beq_iff_eq, k1]; (repeat' split) <;> simp_all
    by_cases k : bget t i = 14 ∨ bget t i = 5 ∨ bget t i = 43
    · rw [ite_eq_left (c2.2 k)] at h ⊢; rw [ite_eq_left k]
      exact t286_sound L n _ _ a2 h
    rw [ite_eq_right (fun e => k (c2.1 e))] at h ⊢; rw [ite_eq_right k]
    by_cases k6 : bget t i = 6
    · rw [ite_eq_left (bT k6)] at h ⊢; rw [ite_eq_left k6]
      have hc : t164 16777216 t (t0 t i) 0 ≠ 0 := by intro e; rw [ite_eq_left (bT e)] at h; exact h rfl
      rw [ite_eq_right (bN hc)] at h ⊢
      have C := PrjSpec.t164_ok L 16777216 ((t.drop i.toNat).length + 1) (t0 t i) 0 a2 (by omega) (by have := a.lt; simp; omega) (by simp; omega)
      rw [show (0 : UInt64).toNat = 0 from rfl] at C
      split at C
      · exact absurd C hc
      · rename_i r e
        obtain ⟨-, -, C2, rfl⟩ := C
        rw [e, Option.bind_some]; exact t286_sound L n _ _ C2 h
    rw [ite_eq_right (bN k6)] at h ⊢; rw [ite_eq_right k6]
    by_cases k30 : bget t i = 30 ∧ bget t (t0 t i) = 31
    · obtain ⟨k30, k31⟩ := k30
      rw [ite_eq_left (by rw [ite_eq_left (bT k30)]; exact bT k31)] at h ⊢
      have l31 := lt_of_hd (by decide) k31
      rw [ite_eq_left ⟨k30, (head_drop t _ 31 (by decide)).2 k31⟩, tail_drop L l31]
      exact t286_sound L n _ _ (by rw [add1 (by omega)]; omega) h
    · rw [ite_eq_right] at h
      · exact absurd rfl h
      · by_cases k : bget t i = 30
        · rw [ite_eq_left (bT k)]; exact bN fun e => k30 ⟨k, e⟩
        · rw [ite_eq_right (bN k)]; decide

/-! ### the defs over a list (t287) -/

/-- `s` holds the table: three words for each def, the range of its name and the number of the parameters before the list -/
def RepD (t : Buf) : W → Defs → Prop
  | [], [] => True
  | x :: y :: j :: s, (nm, m) :: ds => x.toNat ≤ y.toNat ∧ y.toNat ≤ t.length ∧ nm = slice t x.toNat y.toNat ∧ m = j.toNat ∧ m < 16777216 ∧ RepD t s ds
  | _, _ => False

theorem repD_add : ∀ {s : W} {ds : Defs}, RepD t s ds → ∀ {x y j : UInt64}, x.toNat ≤ y.toNat → y.toNat ≤ t.length → j.toNat < 16777216 →
    RepD t (s ++ [x, y, j]) (ds ++ [(slice t x.toNat y.toNat, j.toNat)])
  | [], [], _, _, _, _, h1, h2, h3 => ⟨h1, h2, rfl, rfl, h3, trivial⟩
  | _ :: _ :: _ :: _, (_, _) :: _, h, _, _, _, h1, h2, h3 => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
    exact ⟨a1, a2, a3, a4, a5, repD_add a6 h1 h2 h3⟩

theorem repD_len : ∀ {s : W} {ds : Defs}, RepD t s ds → s.length = 3 * ds.length
  | [], [], _ => rfl
  | _ :: _ :: _ :: _, (_, _) :: _, h => by have := repD_len h.2.2.2.2.2; simp only [List.length_cons, this]; omega

theorem get_drop {s : Buf} {p : UInt64} {x : UInt64} {r : W} (h : s.drop p.toNat = x :: r) : p.toNat < s.length ∧ bget s p = x ∧ s.drop (p.toNat + 1) = r := by
  have hl : p.toNat < s.length := by
    apply Classical.byContradiction; intro c; rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
  rw [head_bget s p hl] at h; injection h with h1 h2; exact ⟨hl, h1, h2⟩

theorem t287_eq (L : t.length < 16777216) {i e : UInt64} (hi : i.toNat ≤ e.toNat) (he : e.toNat ≤ t.length) {s : Buf} (hs : s.length < 16777216) :
    ∀ (n : Nat) (p : UInt64) (ds : Defs), RepD t (s.drop p.toNat) ds → ds.length < n → p.toNat ≤ s.length →
      (t287 n t s p i e).toNat = match ds.lookup (slice t i.toNat e.toNat) with | none => 0 | some j => j + 1
  | 0, _, _, _, h, _ => by omega
  | n + 1, p, ds, h, hn, hp => by
    simp only [t287]
    match hd : s.drop p.toNat, ds, h with
    | [], [], _ =>
      have : s.length ≤ p.toNat := List.drop_eq_nil_iff.1 hd
      rw [ite_eq_right (fun c => by have := (lt_bsize hs).1 c; omega)]; rfl
    | x :: y :: j :: r, (nm, m) :: ds, h =>
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
      obtain ⟨p1, g1, d1⟩ := get_drop hd
      have e1 := add1 (p := p) (by omega)
      rw [← e1] at d1
      obtain ⟨p2, g2, d2⟩ := get_drop d1
      have e2 := add2 (p := p) (by omega)
      rw [show (p + 1).toNat + 1 = (p + 2).toNat by omega] at d2
      obtain ⟨p3, g3, d3⟩ := get_drop d2
      have e3 : (p + 3).toNat = p.toNat + 3 := addU (k := 3) (by omega) (by decide)
      rw [ite_eq_left ((lt_bsize hs).2 p1), g1, g2, g3, List.lookup_cons]
      have T := t150_eq t x y i e L a1 a2 hi he
      by_cases k : t150 t x y i e = 1
      · rw [ite_eq_left (bT k)]
        have : (slice t i.toNat e.toNat == nm) = true := by rw [a3, T.1 k]; simp
        rw [this]; dsimp only; rw [add1 (by omega), a4]
      · rw [ite_eq_right (bN k)]
        have : (slice t i.toNat e.toNat == nm) = false := by rw [a3]; simpa using fun e' => k (T.2 e'.symm)
        rw [this]; dsimp only
        exact t287_eq L hi he hs n (p + 3) ds (by rw [e3, show p.toNat + 3 = (p + 2).toNat + 1 by omega, d3]; exact a6) (by simpa using hn) (by omega)

/-! ### the open calls (`q`, `d`) -/

/-- `q` holds the places of `qs`, the last one first -/
def RepQ (t q : Buf) (d : UInt64) (qs : List Nat) : Prop :=
  qs.length = d.toNat ∧ d.toNat ≤ q.length ∧ ∀ j, j < d.toNat → (q.getD j 0).toNat ≤ t.length ∧ qs.getD (d.toNat - 1 - j) 0 = t.length - (q.getD j 0).toNat

theorem repQ_nil : RepQ t bnew 0 [] := ⟨rfl, by simp [bnew], fun j hj => by simp at hj⟩

theorem repQ_push {q : Buf} {d p : UInt64} {qs : List Nat} (h : RepQ t q d qs) (hq : q.length < 16777216) (hd : d.toNat + 1 < 16777216) (hp : p.toNat ≤ t.length) :
    RepQ t (t18 q d p) (d + 1) ((t.length - p.toNat) :: qs) ∧ (t18 q d p).length ≤ max q.length (d.toNat + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hd1 : (d + 1).toNat = d.toNat + 1 := add1 (by omega)
  have key : (t18 q d p).length = max q.length (d.toNat + 1) ∧ ∀ j, j < d.toNat + 1 → (t18 q d p).getD j 0 = if j = d.toNat then p else q.getD j 0 := by
    unfold t18
    by_cases hlt : d < bsize q
    · rw [ite_eq_left hlt]; have hl := (lt_bsize hq).1 hlt
      refine ⟨by simp [bset]; omega, fun j hj => ?_⟩
      simp only [bset, List.getD_eq_getElem?_getD, List.getElem?_set]
      by_cases e : j = d.toNat
      · subst e; simp [hl]
      · simp [Ne.symm e, e]
    · rw [ite_eq_right hlt]
      have : d.toNat = q.length := by have := (not_congr (lt_bsize hq)).1 hlt; omega
      refine ⟨by simp [bpush]; omega, fun j hj => ?_⟩
      simp only [bpush, List.getD_eq_getElem?_getD]
      by_cases e : j = d.toNat
      · subst e; simp [this]
      · rw [List.getElem?_append_left (by omega)]; simp [e]
  refine ⟨⟨by simp [h1, hd1], by rw [key.1, hd1]; omega, fun j hj => ?_⟩, Nat.le_of_eq key.1⟩
  rw [hd1] at hj ⊢
  rw [key.2 j hj]
  by_cases e : j = d.toNat
  · subst e; rw [ite_eq_left rfl]; exact ⟨hp, by simp⟩
  · rw [ite_eq_right e, show d.toNat + 1 - 1 - j = (d.toNat - 1 - j) + 1 by omega]; simpa using h3 j (by omega)

theorem repQ_pop {q : Buf} {d : UInt64} {qs : List Nat} (h : RepQ t q d qs) (hd : d ≠ 0) : RepQ t q (d - 1) qs.tail ∧ (d - 1).toNat = d.toNat - 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have d0 : d.toNat ≠ 0 := fun e => hd (UInt64.toNat_inj.1 e)
  have hd1 : (d - 1).toNat = d.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
  refine ⟨⟨by simp [h1, hd1], by omega, fun j hj => ?_⟩, hd1⟩
  rw [hd1] at hj ⊢
  have := h3 j (by omega)
  refine ⟨this.1, ?_⟩
  rw [← this.2]
  cases qs with
  | nil => simp at h1; omega
  | cons a qs => simp only [List.tail_cons]; rw [show d.toNat - 1 - j = (d.toNat - 1 - 1 - j) + 1 by omega]; simp

/-- the place at the top -/
theorem repQ_top {q : Buf} {d i : UInt64} {qs : List Nat} (h : RepQ t q d qs) (hi : i.toNat ≤ t.length) :
    ((if (d == 0) = true then k1 else if (bget q (d - 1) == i) = true then 0 else 1) == 0) = true ↔ qs.head? = some (t.length - i.toNat) := by
  obtain ⟨h1, h2, h3⟩ := h
  by_cases d0 : d = 0
  · subst d0
    have : qs = [] := List.length_eq_zero_iff.1 (by simpa using h1)
    subst this; simp [k1]
  have dn : d.toNat ≠ 0 := fun e => d0 (UInt64.toNat_inj.1 e)
  have hd1 : (d - 1).toNat = d.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
  rw [ite_eq_right (bN d0)]
  have T := h3 (d.toNat - 1) (by omega)
  rw [show d.toNat - 1 - (d.toNat - 1) = 0 by omega, ← hd1, ← BufL.bget_eq_getD] at T
  cases qs with
  | nil => simp at h1; omega
  | cons a qs =>
    simp only [List.getD_cons_zero] at T
    simp only [List.head?_cons, Option.some.injEq, T.2]
    by_cases k : bget q (d - 1) = i
    · subst k; simp
    · rw [ite_eq_right (bN k)]
      have : (bget q (d - 1)).toNat ≠ i.toNat := fun e => k (UInt64.toNat_inj.1 e)
      constructor
      · intro c; exact absurd c (by decide)
      · intro c; omega

/-! ### the words of an arm (t289) -/

/-- the three names in `w` -/
structure RepW (t w : Buf) (x b r : W) : Prop where
  x : Rng t (bget w 0) (bget w 1) x
  b : Rng t (bget w 2) (bget w 3) b
  r : Rng t (bget w 4) (bget w 5) r

theorem t288_eq (L : t.length < 16777216) {w : Buf} {x b r : W} (h : RepW t w x b r) {i : UInt64} (hi : i.toNat ≤ t.length) :
    t288 t w i = 1 ↔ (hid x (t.drop i.toNat) = true ∨ hid b (t.drop i.toNat) = true ∨ hid r (t.drop i.toNat) = true) := by
  rw [← t283_eq L h.x hi, ← t283_eq L h.b hi, ← t283_eq L h.r hi]
  unfold t288
  simp only [beq_iff_eq]
  by_cases h1 : t283 t (bget w 0) (bget w 1) i = 1
  · simp [h1]
  · by_cases h2 : t283 t (bget w 2) (bget w 3) i = 1
    · simp [h1, h2]
    · simp [h1, h2]

theorem t289_sound (L : t.length < 16777216) {s w : Buf} {ds : Defs} {x b r : W} (hs : RepD t s ds) (hsl : s.length < 16777216) (hw : RepW t w x b r) {e : UInt64} (he : e.toNat ≤ t.length) :
    ∀ (n f : Nat) (i : UInt64) (q : Buf) (d : UInt64) (o : Buf) (qs : List Nat), i.toNat ≤ t.length → t.length - i.toNat < f → RepQ t q d qs → q.length < 16777216 →
      d.toNat ≤ i.toNat → t289 n t s w e i q d o ≠ [] →
      ∃ W, body ds x b r (t.length - e.toNat) f qs (t.drop i.toNat) = some W ∧ t289 n t s w e i q d o = o ++ W
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => absurd rfl h
  | n + 1, f, i, q, d, o, qs, hi, hf, hq, hql, hd, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have no : (bnew : Buf) ≠ [] → False := fun e => e rfl
    simp only [t289] at h ⊢
    simp only [body, List.length_drop]
    by_cases hlt : i < e
    case neg =>
      rw [ite_eq_right hlt]
      have := (not_congr UInt64.lt_iff_toNat_lt).1 hlt
      exact ⟨[], by rw [ite_eq_left (by omega)], by simp⟩
    have hl := UInt64.lt_iff_toNat_lt.1 hlt
    rw [ite_eq_left hlt] at h ⊢
    rw [ite_eq_right (show ¬ t.length - i.toNat ≤ t.length - e.toNat by omega)]
    have c1 : t0 t i ≠ 0 := by intro e; rw [ite_eq_left (bT e)] at h; exact no h
    rw [ite_eq_right (bN c1)] at h ⊢
    have a := at_tok t i L (by omega) c1
    have a1 := a.lt
    have a2 := a.le
    rw [a.sp, Option.bind_some]
    have IH := fun q d o qs => t289_sound L hs hsl hw he n f (t0 t i) q d o qs a2 (by omega)
    have H := t288_eq L hw hi
    have D := t287_eq L (Nat.le_of_lt a1) a2 hsl 16777216 0 ds (by simpa using hs) (by have := repD_len hs; omega) (by simp)
    have cp : ∀ O, t6 16777216 t i (t0 t i) O = O ++ slice t i.toNat (t0 t i).toNat := fun O => t6_eq _ t _ _ _ L a2 (by omega) (by omega)
    simp only [cp] at h ⊢
    have h14 := a.hd14
    generalize hA : slice t i.toNat (t0 t i).toNat = A at *
    -- the list of a call
    by_cases top : qs.head? = some (t.length - i.toNat)
    · rw [ite_eq_left ((repQ_top hq hi).2 top)] at h ⊢
      rw [ite_eq_left top]
      have d0 : d ≠ 0 := by
        rintro rfl
        have : qs = [] := List.length_eq_zero_iff.1 (by simpa using hq.1)
        rw [this] at top; cases top
      obtain ⟨hq', hd'⟩ := repQ_pop hq d0
      have T : ((if (t282 t (bget w 4) (bget w 5) == 1) = true then t150 t i (t0 t i) (bget w 4) (bget w 5) else 0) == 1) = true ↔ (A = r ∧ r ≠ WILD) := by
        have e2 := t282_eq L hw.r
        have An : A ≠ [] := by rintro e; rw [e] at hA; have := congrArg List.length hA; rw [slice_len (by omega) a2] at this; simp at this; omega
        rcases hw.r with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
        · rw [r1, r2]; rw [r3]
          constructor
          · intro c; exact absurd c (by rw [ite_eq_right (show ¬ (t282 t 0 0 == 1) = true from by exact (by decide : ¬ ((0 : UInt64) == 1) = true))]; decide)
          · rintro ⟨c, -⟩; exact absurd c An
        · have E := t150_eq t i (t0 t i) _ _ L (by omega) a2 (Nat.le_of_lt r1) r2
          rw [hA, ← r3] at E
          by_cases k : (t282 t (bget w 4) (bget w 5) == 1) = true
          · rw [ite_eq_left k, beq_iff_eq, E]
            rw [k] at e2
            have : r ≠ WILD := by have := e2.symm; simp only [Bool.and_eq_true, bne_iff_ne] at this; exact this.2
            exact ⟨fun c => ⟨c, this⟩, fun c => c.1⟩
          · rw [ite_eq_right k]
            constructor
            · intro c; exact absurd c (by decide)
            · rintro ⟨c1, c2⟩; exfalso; apply k; rw [e2, ← c1]; rw [← c1] at c2; simp [An, c2]
      by_cases k : A = r ∧ r ≠ WILD
      · rw [ite_eq_left (T.2 k)] at h ⊢; rw [ite_eq_left k]
        obtain ⟨W, W1, W2⟩ := IH _ _ _ _ hq' hql (by omega) h
        exact ⟨_, by rw [W1]; rfl, by rw [W2]; simp [t280_eq, t281_eq, bpush, N, X, I, ONE]⟩
      rw [ite_eq_right (fun c => k (T.1 c))] at h ⊢; rw [ite_eq_right k]
      have T2 : ((if (bget t i == 14) = true then if (t288 t w i == 1) = true then 1 else t287 16777216 t s 0 i (t0 t i) else 1) == 0) = true →
          ¬ (A.head? ≠ some 14 ∨ hid x (t.drop i.toNat) = true ∨ hid b (t.drop i.toNat) = true ∨ hid r (t.drop i.toNat) = true ∨ (ds.lookup A).isSome = true) := by
        intro c
        by_cases k14 : bget t i = 14
        case neg => rw [ite_eq_right (bN k14)] at c; exact absurd c (by decide)
        rw [ite_eq_left (bT k14)] at c
        by_cases k88 : t288 t w i = 1
        · rw [ite_eq_left (bT k88)] at c; exact absurd c (by decide)
        rw [ite_eq_right (bN k88), beq_iff_eq] at c
        rw [c] at D
        rintro (c | c | c | c | c)
        · exact c (h14.2 k14)
        · exact k88 (H.2 (.inl c))
        · exact k88 (H.2 (.inr (.inl c)))
        · exact k88 (H.2 (.inr (.inr c)))
        · cases hh : ds.lookup A with
          | none => rw [hh] at c; cases c
          | some j => rw [hh] at D; simp at D
      by_cases c : ((if (bget t i == 14) = true then if (t288 t w i == 1) = true then 1 else t287 16777216 t s 0 i (t0 t i) else 1) == 0) = true
      · rw [ite_eq_left c] at h ⊢
        rw [ite_eq_right (T2 c)]
        obtain ⟨W, W1, W2⟩ := IH _ _ _ _ hq' hql (by omega) h
        exact ⟨_, by rw [W1]; rfl, by rw [W2]; simp [t281_eq, bpush, ZERO]⟩
      · rw [ite_eq_right c] at h; exact (no h).elim
    rw [ite_eq_right (fun c => top ((repQ_top hq hi).1 c))] at h ⊢; rw [ite_eq_right top]
    have copy : t289 n t s w e (t0 t i) q d (o ++ A) ≠ [] → ∃ W, (body ds x b r (t.length - e.toNat) f qs (t.drop (t0 t i).toNat)).map (A ++ ·) = some W ∧
        t289 n t s w e (t0 t i) q d (o ++ A) = o ++ W := by
      intro h
      obtain ⟨W, W1, W2⟩ := IH _ _ _ _ hq hql (by omega) h
      exact ⟨_, by rw [W1]; rfl, by rw [W2]; simp⟩
    by_cases k14 : bget t i = 14
    case neg =>
      rw [ite_eq_right (bN k14)] at h ⊢; rw [ite_eq_right (fun c => k14 (h14.1 c))]
      exact copy h
    rw [ite_eq_left (bT k14)] at h ⊢; rw [ite_eq_left (h14.2 k14)]
    have U := t285_eq L hw.b hi
    by_cases k85 : (t285 t (bget w 2) (bget w 3) i == 1) = true
    · rw [ite_eq_left k85] at h ⊢; rw [ite_eq_left (by rw [← U]; exact k85)]
      obtain ⟨W, W1, W2⟩ := IH _ _ _ _ hq hql (by omega) h
      exact ⟨_, by rw [W1]; rfl, by rw [W2]; simp [t280_eq, bpush, X, I]⟩
    rw [ite_eq_right k85] at h ⊢; rw [ite_eq_right (by rw [← U]; exact k85)]
    by_cases k88 : t288 t w i = 1
    · rw [ite_eq_left (bT k88)] at h; exact (no h).elim
    rw [ite_eq_right (bN k88)] at h ⊢; rw [ite_eq_right (fun c => k88 (H.2 c))]
    generalize t287 16777216 t s 0 i (t0 t i) = l at *
    cases hh : ds.lookup A with
    | none =>
      rw [hh] at D
      have l0 : l = 0 := UInt64.toNat_inj.1 D
      rw [ite_eq_left (bT l0)] at h ⊢
      exact copy h
    | some j =>
      rw [hh] at D; dsimp only at D ⊢
      have l0 : l ≠ 0 := by rintro rfl; simp at D
      rw [ite_eq_right (bN l0)] at h ⊢
      have D' : l.toNat = j + 1 := D
      have hj : (l - 1).toNat = j := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp; omega
      by_cases p0 : t286 16777216 t (t0 t i) (l - 1) = 0
      · rw [ite_eq_left (bT p0)] at h; exact (no h).elim
      rw [ite_eq_right (bN p0)] at h ⊢
      obtain ⟨p1, p2⟩ := t286_sound L _ _ _ a2 p0
      generalize t286 16777216 t (t0 t i) (l - 1) = p at *
      rw [hj] at p2
      by_cases hp : p < e
      case neg => rw [ite_eq_right hp] at h; exact (no h).elim
      have hp' := UInt64.lt_iff_toNat_lt.1 hp
      rw [ite_eq_left hp] at h ⊢
      rw [p2, Option.bind_some, ite_eq_right (by simp; omega)]
      obtain ⟨Q1, Q2⟩ := repQ_push hq hql (by omega) p1
      obtain ⟨W, W1, W2⟩ := IH _ _ _ _ Q1 (by omega) (by rw [add1 (by omega)]; omega) h
      exact ⟨_, by rw [List.length_drop, W1]; rfl, by rw [W2]; simp⟩

end LstSpec
