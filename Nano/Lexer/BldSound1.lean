/- Nano/Lexer/BldSound1: the building stage (`C.t400` to `C.t433`, Nano/Lexer/Dsg.lean) against `BldSpec`, first part: the names `%k`, and the scans `has`, `typed`, `nsh`, `plus`. -/
import Nano.Lexer.LstSound1
import Nano.Lexer.BldSpec
namespace BldSpec
open C DsSpec FunSpec CtrSpec LstSpec
variable {t : Buf}

/-- what `t147` says of the token at `i` -/
theorem tok_at (L : t.length < 16777216) (i : UInt64) :
    (t147 t i = 0 ∧ splitTok (t.drop i.toNat) = none) ∨
    (t147 t i ≠ 0 ∧ t147 t i = t0 t i ∧ i.toNat < (t147 t i).toNat ∧ (t147 t i).toNat ≤ t.length ∧ ∃ A, At t i A ∧ splitTok (t.drop i.toNat) = some (A, t.drop (t147 t i).toNat) ∧ slice t i.toNat (t147 t i).toNat = A) := by
  by_cases h : t147 t i = 0
  · exact .inl ⟨h, t147_none L h⟩
  · obtain ⟨h1, h2, h3⟩ := t147_some L h
    have a := h3
    refine .inr ⟨h, h2, ?_, ?_, _, h3, ?_, rfl⟩
    · rw [h2]; exact a.lt
    · rw [h2]; exact a.le
    · rw [a.sp, h2]

theorem t280_nm (k : UInt64) (o : Buf) : t280 k o = o ++ nm k := t280_eq k o

/-- the packed test for a name `%k` -/
theorem t400_eq (L : t.length < 16777216) {i c : UInt64} (hc : c ≠ 0) : (t400 t i == c) = (nm c).isPrefixOf (t.drop i.toNat) := by
  by_cases h : (nm c).isPrefixOf (t.drop i.toNat) = true
  · rw [h, beq_iff_eq]
    obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 h
    have hl : i.toNat + 6 ≤ t.length := by have := congrArg List.length hr; simp [nm] at this; omega
    have g : ∀ (k : Nat), k < 6 → bget t (i + UInt64.ofNat k) = (nm c).getD k 0 := by
      intro k hk
      have e : (i + UInt64.ofNat k).toNat = i.toNat + k := by
        rw [addU (by omega) (by rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]; omega), UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
      rw [BufL.bget_eq_getD, e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← List.getElem?_drop, ← hr, List.getElem?_append_left (by simp [nm]; omega)]
    have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega); have g3 := g 3 (by omega); have g4 := g 4 (by omega); have g5 := g 5 (by omega)
    simp [nm] at g0 g1 g2 g3 g4 g5
    have e5 : (i + 5).toNat = i.toNat + 5 := by rw [addU (k := 5) (by omega) (by decide)]; rfl
    unfold t400
    simp [g0, g1, g2, g3, g4, g5, lt_bsize L, e5]; omega
  · rw [Bool.eq_false_iff.2 h, beq_eq_false_iff_ne]
    intro k
    apply h
    unfold t400 at k
    by_cases b0 : bget t i = 14
    case neg => simp [b0] at k; exact absurd k.symm hc
    by_cases b1 : bget t (i + 1) = 1
    case neg => simp [b0, b1] at k; exact absurd k.symm hc
    by_cases b2 : bget t (i + 2) = 37
    case neg => simp [b0, b1, b2] at k; exact absurd k.symm hc
    by_cases k0 : bget t (i + 3) = 1
    case neg => simp [b0, b1, b2, k0] at k; exact absurd k.symm hc
    by_cases k5 : i + 5 < bsize t
    case neg => simp [b0, b1, b2, k0, k5] at k; exact absurd k.symm hc
    by_cases k6 : bget t (i + 5) = 0
    case neg => simp [b0, b1, b2, k0, k5, k6] at k; exact absurd k.symm hc
    simp [b0, b1, b2, k0, k5, k6] at k
    have k5 := (lt_bsize L).1 k5
    have li : i.toNat < t.length := lt_of_hd (x := 14) (by decide) b0
    have e : ∀ (m : UInt64), m.toNat ≤ 5 → (i + m).toNat = i.toNat + m.toNat := fun m hm => addU (by omega) (by omega)
    have e5 : (i + 5).toNat = i.toNat + 5 := e 5 (by decide)
    have x1 : (i + 1).toNat = i.toNat + 1 := e 1 (by decide)
    have x2 : (i + 2).toNat = i.toNat + 2 := e 2 (by decide)
    have x3 : (i + 3).toNat = i.toNat + 3 := e 3 (by decide)
    have x4 : (i + 4).toNat = i.toNat + 4 := e 4 (by decide)
    have c0 := head_bget t i li
    have c1 := head_bget t (i + 1) (by omega)
    have c2 := head_bget t (i + 2) (by omega)
    have c3 := head_bget t (i + 3) (by omega)
    have c4 := head_bget t (i + 4) (by omega)
    have c5 := head_bget t (i + 5) (by omega)
    rw [x1] at c1; rw [x2] at c2; rw [x3] at c3; rw [x4] at c4; rw [e5] at c5
    rw [c0, c1, c2, c3, c4, c5, b0, b1, b2, k0, k, k6]
    simp [nm, List.isPrefixOf]

/-- a token at `i` is `%c` if the name stands there -/
theorem nm_tok {i c : UInt64} {A : W} (a : At t i A) : A = nm c ↔ (nm c).isPrefixOf (t.drop i.toNat) = true := by
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro rfl; rw [splitTok_app a.sp]; exact List.prefix_append _ _
  · rintro ⟨r, hr⟩
    have sp := a.sp; rw [← hr] at sp
    have : splitTok (nm c ++ r) = some (nm c, r) := by simp [splitTok, identTok, nm]
    rw [this] at sp; injection sp with sp; injection sp with sp; exact sp.symm

theorem nm_tokB (L : t.length < 16777216) {i c : UInt64} {A : W} (hc : c ≠ 0) (a : At t i A) : (A == nm c) = (t400 t i == c) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, nm_tok a, t400_eq L hc]

/-- one of the three marks -/
theorem t401_eq (L : t.length < 16777216) (i : UInt64) : (t401 (t400 t i) == 1) = (T.isPrefixOf (t.drop i.toNat) || B.isPrefixOf (t.drop i.toNat) || C.isPrefixOf (t.drop i.toNat)) := by
  rw [show T = nm 116 from rfl, show B = nm 98 from rfl, show C = nm 99 from rfl, ← t400_eq L (by decide), ← t400_eq L (by decide), ← t400_eq L (by decide)]
  unfold t401
  by_cases h1 : t400 t i = 116
  · simp [h1]
  by_cases h2 : t400 t i = 98
  · simp [h2]
  by_cases h3 : t400 t i = 99
  · simp [h3]
  simp [h1, h2, h3]

theorem hd31 (i : UInt64) : ((t.drop i.toNat).head? != some 31) = !(bget t i == 31) := by
  have := head_drop t i 31 (by decide)
  by_cases h : bget t i = 31
  · rw [this.2 h, h]; rfl
  · have : (t.drop i.toNat).head? ≠ some 31 := fun c => h (this.1 c)
    rw [bne_iff_ne.2 this, beq_eq_false_iff_ne.2 h]; rfl

/-- **`t402` is `has`** -/
theorem t402_eq (L : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) : ∀ (n f : Nat) (i : UInt64), t.length - i.toNat < n → t.length - i.toNat < f → i.toNat ≤ t.length →
    (t402 n t i e == 1) = has (t.length - e.toNat) f (t.drop i.toNat)
  | 0, _, _, h, _, _ => by omega
  | _, 0, _, _, h, _ => by omega
  | n + 1, f + 1, i, h1, h2, h3 => by
    simp only [t402, has, List.length_drop]
    by_cases hlt : i < e
    case neg =>
      have := (not_congr UInt64.lt_iff_toNat_lt).1 hlt
      rw [ite_eq_right hlt, ite_eq_left (by omega)]; rfl
    have hl := UInt64.lt_iff_toNat_lt.1 hlt
    rw [ite_eq_left hlt, ite_eq_right (show ¬ t.length - i.toNat ≤ t.length - e.toNat by omega)]
    by_cases c0 : t0 t i = 0
    · rw [ite_eq_left (bT c0), DsSpec.t0_none t i L (by omega) c0]; rfl
    rw [ite_eq_right (bN c0)]
    have a := at_tok t i L (by omega) c0
    have a1 := a.lt; have a2 := a.le
    rw [a.sp]
    have IH := t402_eq L he n f (t0 t i) (by omega) (by omega) a2
    have nT := nm_tokB L (c := 116) (by decide) a; have nB := nm_tokB L (c := 98) (by decide) a; have nC := nm_tokB L (c := 99) (by decide) a
    have o86 := a.one 86 (by decide) (by decide); have o87 := a.one 87 (by decide) (by decide); have o30 := a.one 30 (by decide) (by decide)
    have h14 := a.hd14
    dsimp only
    rw [show T = nm 116 from rfl, show B = nm 98 from rfl, show C = nm 99 from rfl, nT, nB, nC, hd31, ← IH]
    generalize slice t i.toNat (t0 t i).toNat = A at *
    by_cases k1 : bget t i = 86
    · rw [ite_eq_left (bT k1), o86.2 k1]; rfl
    rw [ite_eq_right (bN k1)]
    by_cases k2 : bget t i = 87
    · rw [ite_eq_left (bT k2), o87.2 k2]; rfl
    rw [ite_eq_right (bN k2)]
    have n86 : (A == [86]) = false := by simpa using fun c => k1 (o86.1 c)
    have n87 : (A == [87]) = false := by simpa using fun c => k2 (o87.1 c)
    rw [n86, n87]
    by_cases k3 : bget t i = 14
    · have n30 : (A == [30]) = false := by simpa using fun c => (by rw [o30.1 c] at k3; exact absurd k3 (by decide) : False)
      rw [n30, k3]
      simp only [beq_self_eq_true, ite_true, t401]
      by_cases x1 : t400 t i = 116
      · simp [x1]
      by_cases x2 : t400 t i = 98
      · simp [x2]
      by_cases x3 : t400 t i = 99
      · simp [x3]
      simp [x1, x2, x3]
    · have z : t400 t i = 0 := by unfold t400; simp [k3]
      rw [ite_eq_right (bN k3), z]
      by_cases k4 : bget t i = 30
      · rw [o30.2 k4, k4]; by_cases k5 : bget t (t0 t i) = 31 <;> simp [k5]
      · have n30 : (A == [30]) = false := by simpa using fun c => k4 (o30.1 c)
        rw [n30, ite_eq_right (bN k4)]; simp

theorem hd {t : Buf} (i k : UInt64) (hk : k ≠ 0) : ((t.drop i.toNat).head? = some k) = (bget t i = k) := propext (head_drop t i k hk)

/-- **`t403` is `typed`** -/
theorem t403_eq (L : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) : ∀ (n f : Nat) (i : UInt64), t.length - i.toNat < n → t.length - i.toNat < f → i.toNat ≤ t.length →
    (t403 n t i e == 1) = typed (t.length - e.toNat) f (t.drop i.toNat)
  | 0, _, _, h, _, _ => by omega
  | _, 0, _, _, h, _ => by omega
  | n + 1, f + 1, i, h1, h2, h3 => by
    simp only [t403, typed, List.length_drop]
    by_cases hlt : i < e
    case neg =>
      have := (not_congr UInt64.lt_iff_toNat_lt).1 hlt
      rw [ite_eq_right hlt, ite_eq_left (by omega)]; rfl
    have hl := UInt64.lt_iff_toNat_lt.1 hlt
    rw [ite_eq_left hlt, ite_eq_right (show ¬ t.length - i.toNat ≤ t.length - e.toNat by omega)]
    by_cases c0 : t0 t i = 0
    · rw [ite_eq_left (bT c0), DsSpec.t0_none t i L (by omega) c0]; rfl
    rw [ite_eq_right (bN c0)]
    have a := at_tok t i L (by omega) c0
    have a1 := a.lt; have a2 := a.le
    rw [a.sp]
    have IH := t403_eq L he n f (t0 t i) (by omega) (by omega) a2
    have M := t401_eq L (t0 t i)
    have o := fun x h5 h14 => a.one x h5 h14
    have hh := a.hd
    dsimp only
    rw [← IH, ← M]
    generalize slice t i.toNat (t0 t i).toNat = A at *
    simp only [hh, Option.some.injEq, o 30 (by decide) (by decide), o 31 (by decide) (by decide), o 15 (by decide) (by decide), o 86 (by decide) (by decide), o 87 (by decide) (by decide)]
    have e42 : (A == [PUT]) = (bget t i == 42) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact o 42 (by decide) (by decide)
    have e6 : (A == [6]) = (bget t i == 6) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact o 6 (by decide) (by decide)
    rw [e42, e6]
    generalize bget t i = k at *
    by_cases k14 : k = 14
    · subst k14; simp
    by_cases k42 : k = 42
    · subst k42; simp
    by_cases k6 : k = 6
    · subst k6; simp
    by_cases k5 : k = 5
    · subst k5; simp [C.k1]
    by_cases k30 : k = 30
    · subst k30; simp
    by_cases k31 : k = 31
    · subst k31; simp
    by_cases k15 : k = 15
    · subst k15; simp
    by_cases k86 : k = 86
    · subst k86; simp
    by_cases k87 : k = 87
    · subst k87; simp
    simp [k14, k42, k6, k5, k30, k31, k15, k86, k87]

/-- **`t416` is `plus`** -/
theorem t416_eq (L : t.length < 16777216) {z : UInt64} (z5 : z ≠ 5) (z14 : z ≠ 14) : ∀ (n f : Nat) (i d : UInt64), t.length - i.toNat < n → t.length - i.toNat < f → i.toNat ≤ t.length → d.toNat ≤ i.toNat →
    (t416 n t i z d == 1) = plus z f (t.drop i.toNat) d.toNat
  | 0, _, _, _, h, _, _, _ => by omega
  | _, 0, _, _, _, h, _, _ => by omega
  | n + 1, f + 1, i, d, h1, h2, h3, h4 => by
    simp only [t416, plus]
    rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, -, a1, a2, A, a, sp, -⟩
    · rw [ite_eq_left (bT c0), sn]; rfl
    rw [ite_eq_right (bN c0), sp]
    have o := fun x h5 h14 => a.one x h5 h14
    have IH := fun d => t416_eq L z5 z14 n f (t147 t i) d (by omega) (by omega) a2
    dsimp only
    simp only [o 87 (by decide) (by decide), o z z5 z14, o 34 (by decide) (by decide), o 18 (by decide) (by decide), o 13 (by decide) (by decide), o 7 (by decide) (by decide), o 6 (by decide) (by decide)]
    generalize bget t i = k at *
    have d0 : (d == 0) = decide (d.toNat = 0) := by rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
    have dp : (d + 1).toNat = d.toNat + 1 := add1 (by omega)
    have IH' := IH (if (k == 6) = true then d + 1 else if (k == 7) = true then (if (d == 0) = true then 0 else d - 1) else d) (by
      repeat' split
      · omega
      · simp
      · rename_i h; have : d.toNat ≠ 0 := by rw [d0] at h; simpa using h
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp; omega
      · omega)
    by_cases hd : d = 0
    · subst hd
      by_cases k87 : k = 87
      · subst k87; simp
      by_cases kz : k = z
      · subst kz; simp [k87, C.k1]
      by_cases k34 : k = 34
      · subst k34; simp [kz]
      by_cases k18 : k = 18
      · subst k18; simp [kz]
      by_cases k13 : k = 13
      · subst k13; simp [kz]
      by_cases k7 : k = 7
      · subst k7; simp [kz]
      simp [k87, kz, k34, k18, k13, k7]
      by_cases k6 : k = 6
      · subst k6; simpa using IH'
      · simpa [k6, k7] using IH'
    · have dn : d.toNat ≠ 0 := by rw [← UInt64.toNat_inj] at hd; simpa using hd
      have dm : (d - 1).toNat = d.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
      simp only [hd, dn, beq_iff_eq, ite_false, false_and] at IH' ⊢
      simp only [show ((0 : UInt64) = 87) = False by decide, show ((0 : UInt64) = 1) = False by decide, ite_false]
      rw [IH']
      by_cases k6 : k = 6
      · subst k6; simp [dp]
      by_cases k7 : k = 7
      · subst k7; simp [dm]
      simp [k6, k7]

theorem dn1 {d : UInt64} (hd : ¬ d = 0) : (d - 1).toNat = d.toNat - 1 := by
  have dn : d.toNat ≠ 0 := by rw [← UInt64.toNat_inj] at hd; simpa using hd
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
theorem dn0 {d : UInt64} (hd : ¬ d = 0) : ¬ d.toNat = 0 := by rw [← UInt64.toNat_inj] at hd; simpa using hd

/-- the depth after a token -/
theorem dep {d k : UInt64} (hd : d.toNat < 16777216) :
    (if (k == 6) = true then d + 1 else if (k == 7) = true then (if (d == 0) = true then 0 else d - 1) else d).toNat = (if k = 6 then d.toNat + 1 else if k = 7 then d.toNat - 1 else d.toNat) := by
  by_cases k6 : k = 6
  · subst k6; simpa using add1 hd
  by_cases k7 : k = 7
  · subst k7
    by_cases h0 : d = 0
    · subst h0; simp
    · simpa [h0] using dn1 h0
  simp [k6, k7]

/-- **`t405` is `nsh`** -/
theorem t405_eq (L : t.length < 16777216) {z : UInt64} (z5 : z ≠ 5) (z14 : z ≠ 14) : ∀ (n f : Nat) (i a b p c d : UInt64), t.length - i.toNat < n → t.length - i.toNat < f → i.toNat ≤ t.length →
    c.toNat ≤ i.toNat → d.toNat ≤ i.toNat → (b = 0 ∨ b = 1) → p.toNat < 3 → (t405 n t i z a b p c d == 1) = nsh z f (t.drop i.toNat) (a == 1) (b == 1) p.toNat c.toNat d.toNat
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by omega
  | _, 0, _, _, _, _, _, _, _, h, _, _, _, _, _ => by omega
  | n + 1, f + 1, i, a, b, p, c, d, h1, h2, h3, h4, h5, h6, h7 => by
    simp only [t405, nsh]
    have p0 : (p == 0) = (p.toNat == 0) := by rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
    have p2 : (p == 2) = (p.toNat == 2) := by rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
    have R : ((if (p == 0) = true then 0 else b) == 1) = ((b == 1) && (p.toNat != 0)) := by
      rw [p0]; by_cases q : p.toNat = 0 <;> simp [q]
    rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, -, a1, a2, A, at', sp, sA⟩
    · rw [ite_eq_left (bT c0), sn]; exact R
    rw [ite_eq_right (bN c0), sp]
    have o := fun x h5 h14 => at'.one x h5 h14
    have oB : ∀ x, x ≠ 5 → x ≠ 14 → (A == [x]) = (bget t i == x) := fun x h5 h14 => by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact o x h5 h14
    have IH := fun a b p c d => t405_eq L z5 z14 n f (t147 t i) a b p c d (by omega) (by omega) a2
    have m : (t2 t i (t147 t i) == 1) = (A == MATCH) := by
      rw [t2_eq t _ _ L a1 a2, sA]; by_cases q : A = MATCH <;> simp [q]
    have h5' : (A.head? == some 5) = (bget t i == 5) := by rw [at'.hd]; simp
    have nx : ∀ x : UInt64, x ≠ 0 → ((t.drop (t147 t i).toNat).head? == some x) = (bget t (t147 t i) == x) := fun x hx => by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact head_drop t _ x hx
    dsimp only
    simp only [o z z5 z14, o 34 (by decide) (by decide), o 18 (by decide) (by decide), o 7 (by decide) (by decide), o 6 (by decide) (by decide), o 87 (by decide) (by decide), o 32 (by decide) (by decide),
      oB 28 (by decide) (by decide), oB 29 (by decide) (by decide), h5', nx 86 (by decide), nx 15 (by decide), nx 31 (by decide)]
    generalize bget t (t147 t i) = hh at *
    have g1 : (if (d == 0) = true then (if (bget t i == 34) = true then (if (c == 0) = true then C.k1 else 0) else if (bget t i == z) = true then 1 else if (bget t i == 18) = true then 1 else 0) else 0) = (1 : UInt64) ↔
        (d.toNat = 0 ∧ if bget t i = 34 then c.toNat = 0 else bget t i = z ∨ bget t i = 18) := by
      have e0 : ∀ x : UInt64, (x == 0) = true ↔ x.toNat = 0 := fun x => by simp [← UInt64.toNat_inj]
      by_cases q0 : d.toNat = 0
      · rw [ite_eq_left ((e0 d).2 q0)]
        by_cases q1 : bget t i = 34
        · by_cases q2 : c.toNat = 0
          · simp [q0, q1, q2, (e0 c).2 q2, C.k1]
          · have : ¬ (c == 0) = true := fun x => q2 ((e0 c).1 x)
            simp [q0, q1, q2, this]
        · by_cases q2 : bget t i = z
          · simp [q0, q1, q2]
            constructor <;> intro _ x <;> exact absurd (q2.trans x) q1
          · by_cases q3 : bget t i = 18 <;> simp [q0, q1, q2, q3]
      · rw [ite_eq_right (fun x => q0 ((e0 d).1 x))]; simp [q0]
    by_cases G : (d.toNat = 0 ∧ if bget t i = 34 then c.toNat = 0 else bget t i = z ∨ bget t i = 18)
    · rw [ite_eq_left (bT (g1.2 G)), ite_eq_left G]; exact R
    rw [ite_eq_right (bN (fun x => G (g1.1 x))), ite_eq_right G]
    have g2 : ((if (p == 2) = true then t2 t i (t147 t i) else 0) == 1) = true ↔ (p.toNat = 2 ∧ A = MATCH) := by
      rw [p2]; by_cases q : p.toNat = 2
      · simp only [q, beq_self_eq_true, ite_true, m, beq_iff_eq, true_and]
      · simp [q]
    by_cases G2 : p.toNat = 2 ∧ A = MATCH
    · rw [ite_eq_left (g2.2 G2), ite_eq_left G2]; rfl
    rw [ite_eq_right (fun x => G2 (g2.1 x)), ite_eq_right G2]
    rw [IH]
    · congr 1
      · generalize bget t i = k
        by_cases q : k = 5
        · subst q
          by_cases w1 : hh = 86
          · simp [w1]
          by_cases w2 : hh = 15
          · simp [w2]
          by_cases w3 : hh = 31
          · simp [w3]
          simp [w1, w2, w3]
        · simp [q]
      · generalize bget t i = k
        by_cases q : k = 28
        · subst q; by_cases w : a = 1 <;> simp [w]
        by_cases q' : k = 29
        · subst q'; by_cases w : a = 1 <;> simp [w]
        simp [q, q']
      · generalize bget t i = k
        by_cases q : k = 87 <;> simp [q]
      · generalize bget t i = k
        by_cases q : k = 32
        · subst q; simpa using add1 (p := c) (by omega)
        by_cases q' : k = 34
        · subst q'; by_cases w : c = 0
          · simp [w]
          · simpa [w] using dn1 w
        simp [q, q']
      · exact dep (by omega)
    · generalize bget t i = k
      by_cases q : k = 32
      · subst q; have := add1 (p := c) (by omega); simp only [beq_self_eq_true, ite_true]; omega
      by_cases q' : k = 34
      · subst q'; by_cases w : c = 0
        · simp [w]
        · have := dn1 w; simp [w]; omega
      simp [q, q']; omega
    · rw [dep (by omega)]; repeat' split
      all_goals omega
    · generalize bget t i = k
      rcases h6 with rfl | rfl
      · repeat' split
        all_goals simp
      · repeat' split
        all_goals simp
    · split
      · decide
      · exact h7

end BldSpec
