/- Nano/Lexer/NameSound: the def-name check `C.j10` (NameC.lean) is sound for `NameSpec.namesOk` (NameSpec.lean):
`j10_sound : C.j10 x = 1 → NameSpec.namesOk x = true`.  One direction only: a name whose hash equals a root name's,
and every name `inst` + capital letter, is rejected too. -/
import Nano.Lexer.NameC
import Nano.Lexer.NameSpec
import Nano.Lexer.NameTabP
namespace NameSpec
open C

theorem nm_cons (b : UInt64) (r : List UInt64) : nm (1 :: b :: r) = b.toNat :: nm r := by rw [nm]
theorem nm_ne {a : UInt64} (h : a ≠ 1) (r : List UInt64) : nm (a :: r) = [] := by
  unfold nm; split
  · rename_i e; cases e; exact absurd rfl h
  · rfl
theorem nm_one : nm [1] = [] := by rw [nm]; all_goals simp
theorem skip_one : skip [1] = [] := by rw [skip]; all_goals simp
theorem skip_cons (b : UInt64) (r : List UInt64) : skip (1 :: b :: r) = skip r := by rw [skip]
theorem skip_ne {a : UInt64} (h : a ≠ 1) (r : List UInt64) : skip (a :: r) = r := by
  unfold skip; split
  · rename_i e; cases e; exact absurd rfl h
  · rename_i e; cases e; rfl
  · rename_i e; cases e

theorem skip_len : ∀ (n : Nat) (r : List UInt64), r.length ≤ n → (skip r).length ≤ r.length
  | 0, r, h => by cases r with | nil => simp [skip] | cons a r => simp at h
  | n + 1, r, h => by
    cases r with
    | nil => simp [skip]
    | cons a r =>
      by_cases ha : a = 1
      · subst ha
        cases r with
        | nil => simp [skip]
        | cons b r =>
          rw [skip_cons]; have := skip_len n r (by simp at h; omega); simp; omega
      · rw [skip_ne ha]; simp

theorem dn_eq (r : List UInt64) : dn r = if r.head? = some 14 then some (nm r.tail) else none := by
  unfold dn; split
  · simp
  · rename_i h
    rcases r with _ | ⟨b, r⟩
    · simp
    · by_cases hb : b = 14
      · subst hb; exact absurd rfl (h r)
      · simp [hb]

theorem tn (i c : UInt64) (h : i.toNat + c.toNat < 2 ^ 64) : (i + c).toNat = i.toNat + c.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

theorem bsz (x : Buf) (hx : x.length < 2 ^ 24) : (bsize x).toNat = x.length := by
  show (x.length.toUInt64).toNat = _; simp; omega

theorem ilt (x : Buf) (hx : x.length < 2 ^ 24) (i : UInt64) : i < bsize x ↔ i.toNat < x.length := by
  rw [UInt64.lt_iff_toNat_lt, bsz x hx]

theorem drop_nil {x : Buf} {k : Nat} (h : x.drop k = []) : x.getD k 0 = 0 := by
  have : x.length ≤ k := by simpa using h
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

theorem drop_cons {x : Buf} {k : Nat} {a : UInt64} {s : List UInt64} (h : x.drop k = a :: s) :
    x.getD k 0 = a ∧ x.drop (k + 1) = s ∧ k < x.length := by
  have hk : k < x.length := by
    rcases Nat.lt_or_ge k x.length with h1 | h1
    · exact h1
    · rw [List.drop_eq_nil_of_le h1] at h; cases h
  refine ⟨?_, ?_, hk⟩
  · have := congrArg (fun l => l.getD 0 0) h
    simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using this
  · have := congrArg List.tail h
    simpa [List.tail_drop] using this

/-- `j1`: the hash of the name -/
theorem j1_ok (x : Buf) (hx : x.length < 2 ^ 24) : ∀ (n : Nat) (i h : UInt64), i.toNat < 2 ^ 25 → x.length ≤ n + i.toNat →
    j1 n x i h = (nm (x.drop i.toNat)).foldl (fun h c => h * 257 + UInt64.ofNat c) h
  | 0, i, h, _, hn => by
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, h, hi, hn => by
    unfold j1
    rcases hs : x.drop i.toNat with _ | ⟨a, s⟩
    · have h0 : bget x i = 0 := drop_nil hs
      rw [h0]; rfl
    · obtain ⟨ha, hs1, hk⟩ := drop_cons hs
      have ha' : bget x i = a := ha
      rw [ha']
      by_cases h1 : a = 1
      · subst h1
        have e1 : (i + 1).toNat = i.toNat + 1 := tn i 1 (by show i.toNat + 1 < _; omega)
        rcases s with _ | ⟨b, s⟩
        · have : ¬ (i + 1 < bsize x) := by
            rw [ilt x hx, e1]; have : x.length ≤ i.toNat + 1 := by simpa using hs1
            omega
          simp only [beq_self_eq_true, ite_true, this, ite_false]; rw [nm_one]; rfl
        · obtain ⟨hb, hs2, hk2⟩ := drop_cons hs1
          have : i + 1 < bsize x := by rw [ilt x hx, e1]; exact hk2
          have hb' : bget x (i + 1) = b := by show x.getD (i + 1).toNat 0 = b; rw [e1]; exact hb
          have e2 : (i + 2).toNat = i.toNat + 2 := tn i 2 (by show i.toNat + 2 < _; omega)
          simp only [beq_self_eq_true, ite_true, this, hb']
          rw [j1_ok x hx n (i + 2) _ (by omega) (by omega), e2, hs2, nm_cons]
          simp [List.foldl_cons]
      · simp only [beq_iff_eq, h1, ite_false]; rw [nm_ne h1]; rfl

theorem nm_inv {r : List UInt64} {a : Nat} {w : List Nat} (h : nm r = a :: w) :
    ∃ (b : UInt64) (s : List UInt64), r = 1 :: b :: s ∧ b.toNat = a ∧ nm s = w := by
  rcases r with _ | ⟨t, r⟩
  · rw [nm] at h; cases h; all_goals simp
  · by_cases h1 : t = 1
    · subst h1
      rcases r with _ | ⟨b, s⟩
      · rw [nm_one] at h; cases h
      · rw [nm_cons] at h; cases h; exact ⟨b, s, rfl, rfl, rfl⟩
    · rw [nm_ne h1] at h; cases h

theorem getD_drop {x : Buf} {k : Nat} {r : List UInt64} (h : x.drop k = r) (j : Nat) : x.getD (k + j) 0 = r.getD j 0 := by
  subst h; simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- `j4`: the shape -/
theorem j4_ok (x : Buf) (i : UInt64) (hi : i.toNat < 2 ^ 25) (h : bad (nm (x.drop i.toNat)) = true) : j4 x i = 1 := by
  rcases hw : nm (x.drop i.toNat) with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨c, w⟩⟩⟩⟩⟩ <;> rw [hw] at h <;>
    try (simp [bad] at h; done)
  obtain ⟨b1, s1, hr, e1, h1⟩ := nm_inv hw
  obtain ⟨b2, s2, rfl, e2, h2⟩ := nm_inv h1
  obtain ⟨b3, s3, rfl, e3, h3⟩ := nm_inv h2
  obtain ⟨b4, s4, rfl, e4, h4⟩ := nm_inv h3
  obtain ⟨b5, s5, rfl, e5, _⟩ := nm_inv h4
  have hb : a1 = 105 ∧ a2 = 110 ∧ a3 = 115 ∧ a4 = 116 ∧ 65 ≤ c ∧ c ≤ 90 := by
    unfold bad at h; split at h
    · rename_i e; cases e; simpa using h
    · cases h
  obtain ⟨rfl, rfl, rfl, rfl, hc1, hc2⟩ := hb
  have g : ∀ (j : UInt64), j.toNat < 16 → bget x (i + j) = (1 :: b1 :: 1 :: b2 :: 1 :: b3 :: 1 :: b4 :: 1 :: b5 :: s5).getD j.toNat 0 := by
    intro j hj
    show x.getD (i + j).toNat 0 = _
    rw [tn i j (by omega)]; exact getD_drop hr _
  have g0 : bget x i = 1 := by have := g 0 (by decide); simpa using this
  have v1 : b1 = 105 := UInt64.toNat_inj.1 e1
  have v2 : b2 = 110 := UInt64.toNat_inj.1 e2
  have v3 : b3 = 115 := UInt64.toNat_inj.1 e3
  have v4 : b4 = 116 := UInt64.toNat_inj.1 e4
  have l1 : (64 : UInt64) < b5 := UInt64.lt_iff_toNat_lt.2 (by rw [e5]; show 64 < c; omega)
  have l2 : b5 < (91 : UInt64) := UInt64.lt_iff_toNat_lt.2 (by rw [e5]; show c < 91; omega)
  unfold j4
  rw [g0, g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide), g 5 (by decide), g 6 (by decide),
    g 7 (by decide), g 8 (by decide), g 9 (by decide)]
  subst v1 v2 v3 v4
  simp [l1, l2]

/-- `j2`: the index after the name -/
theorem j2_ok (x : Buf) (hx : x.length < 2 ^ 24) : ∀ (n : Nat) (i : UInt64), i.toNat ≤ x.length → 0 < n → x.length ≤ n + i.toNat →
    x.drop (j2 n x i).toNat = skip (x.drop i.toNat) ∧ (j2 n x i).toNat ≤ x.length + 1
  | 0, i, _, hp, _ => by omega
  | n + 1, i, hi, _, hn => by
    unfold j2
    have e1 : (i + 1).toNat = i.toNat + 1 := tn i 1 (by show i.toNat + 1 < _; omega)
    rcases hs : x.drop i.toNat with _ | ⟨a, s⟩
    · have h0 : bget x i = 0 := drop_nil hs
      have : x.length ≤ i.toNat := by simpa using hs
      rw [h0]; simp only [show ((0 : UInt64) == 1) = false by decide]
      refine ⟨?_, by simp only [Bool.false_eq_true, ite_false]; omega⟩
      simp only [Bool.false_eq_true, ite_false]; rw [e1, List.drop_eq_nil_of_le (by omega)]; rfl
    · obtain ⟨ha, hs1, hk⟩ := drop_cons hs
      have ha' : bget x i = a := ha
      rw [ha']
      by_cases h1 : a = 1
      · subst h1
        rcases s with _ | ⟨b, s⟩
        · have : ¬ (i + 1 < bsize x) := by
            rw [ilt x hx, e1]; have : x.length ≤ i.toNat + 1 := by simpa using hs1
            omega
          simp only [beq_self_eq_true, ite_true, this, ite_false]
          rw [e1, hs1]; exact ⟨skip_one.symm, by omega⟩
        · obtain ⟨hb, hs2, hk2⟩ := drop_cons hs1
          have : i + 1 < bsize x := by rw [ilt x hx, e1]; exact hk2
          have e2 : (i + 2).toNat = i.toNat + 2 := tn i 2 (by show i.toNat + 2 < _; omega)
          simp only [beq_self_eq_true, ite_true, this]
          by_cases hn0 : n = 0
          · omega
          have := j2_ok x hx n (i + 2) (by omega) (by omega) (by omega)
          rw [e2, hs2] at this; rw [skip_cons]; exact this
      · simp only [beq_iff_eq, h1, ite_false]; rw [e1, hs1, skip_ne h1]; exact ⟨rfl, by omega⟩

/-- `j3`: the walk -/
theorem j3_ok (x : Buf) (hx : x.length < 2 ^ 24) : ∀ (n : Nat) (i : UInt64) (f : Nat), i.toNat < 2 ^ 25 →
    (x.drop i.toNat).length + 1 ≤ f → j3 n x i = 1 → okT f (x.drop i.toNat) = true
  | 0, i, f, _, _, h => by simp [j3] at h
  | n + 1, i, f, hi, hf, h => by
    unfold j3 at h
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rcases hs : x.drop i.toNat with _ | ⟨t, r⟩
    · rfl
    · obtain ⟨ha, hs1, hk⟩ := drop_cons hs
      have ha' : bget x i = t := ha
      rw [hs] at hf; simp only [List.length_cons] at hf
      have e1 : (i + 1).toNat = i.toNat + 1 := tn i 1 (by show i.toNat + 1 < _; omega)
      rw [ite_eq_left ((ilt x hx i).2 hk), ha'] at h
      unfold okT
      by_cases h5 : t = 5
      · simp only [h5, beq_self_eq_true, ite_true] at h ⊢
        have e9 : (i + 9).toNat = i.toNat + 9 := tn i 9 (by show i.toNat + 9 < _; omega)
        have := j3_ok x hx n (i + 9) f (by omega) (by rw [e9, show i.toNat + 9 = (i.toNat + 1) + 8 by omega, ← List.drop_drop, hs1]; simp; omega) h
        rwa [e9, show i.toNat + 9 = (i.toNat + 1) + 8 by omega, ← List.drop_drop, hs1] at this
      simp only [beq_iff_eq, h5, ite_false] at h ⊢
      by_cases h14 : t = 14
      · simp only [h14, ite_true] at h ⊢
        obtain ⟨hd, hb⟩ := j2_ok x hx 16777216 (i + 1) (by omega) (by omega) (by omega)
        rw [e1, hs1] at hd
        have hl := skip_len r.length r (Nat.le_refl _)
        have := j3_ok x hx n _ f (by omega) (by rw [hd]; omega) h
        rwa [hd] at this
      simp only [h14, ite_false] at h ⊢
      have ih : j3 n x (i + 1) = 1 → okT f r = true := fun h' => by
        have := j3_ok x hx n (i + 1) f (by omega) (by rw [e1, hs1]; omega) h'
        rwa [e1, hs1] at this
      by_cases h1 : t = 1
      · simp only [h1, ite_true] at h ⊢
        rw [dn_eq]
        have hh : (bget x (i + 1) = 14) ↔ r.head? = some 14 := by
          show x.getD (i + 1).toNat 0 = 14 ↔ _
          rw [e1]
          rcases r with _ | ⟨b, r⟩
          · rw [drop_nil hs1]; simp
          · rw [(drop_cons hs1).1]; simp
        by_cases hd : r.head? = some 14
        · rw [ite_eq_left (hh.2 hd)] at h
          rw [ite_eq_left hd]; dsimp only
          have e2 : (i + 2).toNat = i.toNat + 2 := tn i 2 (by show i.toNat + 2 < _; omega)
          have ed : x.drop (i + 2).toNat = r.tail := by
            rw [e2, show i.toNat + 2 = (i.toNat + 1) + 1 by omega, ← List.drop_drop, hs1, List.drop_one]
          by_cases h4 : j4 x (i + 2) = 1
          · rw [ite_eq_left h4] at h; cases h
          rw [ite_eq_right h4] at h
          by_cases h9 : j9 (j1 16777216 x (i + 2) 0) = 1
          · rw [ite_eq_left h9] at h; cases h
          rw [ite_eq_right h9] at h
          rw [ih h, Bool.and_true, Bool.not_eq_true', ← Bool.not_eq_true]
          intro hc
          have hm : nm r.tail ∈ rootNames := by simpa using hc
          rcases j9_root hm with hb | hj
          · exact h4 (j4_ok x (i + 2) (by omega) (by rw [ed]; exact hb))
          · apply h9
            rw [j1_ok x hx 16777216 (i + 2) 0 (by omega) (by omega), ed]
            exact hj
        · rw [ite_eq_right (fun e => hd (hh.1 e))] at h
          rw [ite_eq_right hd]; exact ih h
      · simp only [h1, ite_false] at h ⊢
        exact ih h

/-- **the def-name check is sound** -/
theorem j10_sound (x : Buf) (hx : x.length < 2 ^ 64) (h : j10 x = 1) : namesOk x = true := by
  unfold j10 at h
  by_cases hb : bsize x < 16777216
  · rw [ite_eq_left hb] at h
    have hx : x.length < 2 ^ 24 := by
      have : (bsize x).toNat < 16777216 := UInt64.lt_iff_toNat_lt.1 hb
      have e : (bsize x).toNat = x.length % 2 ^ 64 := by show (x.length.toUInt64).toNat = _; simp
      rw [e, Nat.mod_eq_of_lt hx] at this; omega
    exact j3_ok x hx 16777216 0 _ (by decide) (by simp) h
  · rw [ite_eq_right hb] at h; cases h

/-! ## a cheap sufficient check (for C's own text: the kernel cannot afford `rootNames.contains` per def) -/

/-- one character, or a second character that is a digit or `_` (`s10`, `g_999`, `m`): no root name is like that -/
def short : List Nat → Bool
  | [_] => true
  | _ :: d :: _ => (48 ≤ d && d ≤ 57) || d == 95
  | [] => false

theorem short_not_root : rootNames.all (fun w => !short w) = true := by decide +kernel

/-- `okT` with `short` for "not a root name" -/
def okS : Nat → List UInt64 → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, t :: r =>
    if t = 5 then okS f (r.drop 8)
    else if t = 14 then okS f (skip r)
    else if t = 1 then (match dn r with | some w => short w && okS f r | none => okS f r)
    else okS f r

theorem okS_okT : ∀ (f : Nat) (ts : List UInt64), okS f ts = true → okT f ts = true
  | 0, _, h => by simp [okS] at h
  | _ + 1, [], _ => rfl
  | f + 1, t :: r, h => by
    unfold okS at h; unfold okT
    by_cases h5 : t = 5
    · rw [ite_eq_left h5] at h ⊢; exact okS_okT f _ h
    rw [ite_eq_right h5] at h ⊢
    by_cases h14 : t = 14
    · rw [ite_eq_left h14] at h ⊢; exact okS_okT f _ h
    rw [ite_eq_right h14] at h ⊢
    by_cases h1 : t = 1
    · rw [ite_eq_left h1] at h ⊢
      rcases hw : dn r with _ | w
      · rw [hw] at h; exact okS_okT f _ h
      · rw [hw] at h; dsimp only at h ⊢
        rw [Bool.and_eq_true] at h ⊢
        refine ⟨?_, okS_okT f _ h.2⟩
        rw [Bool.not_eq_true', ← Bool.not_eq_true]
        intro hc
        have hm : w ∈ rootNames := by simpa using hc
        have := List.all_eq_true.1 short_not_root _ hm
        simp [h.1] at this
    · rw [ite_eq_right h1] at h ⊢; exact okS_okT f _ h

/-- every def name is `short`: no def is named like a root name -/
theorem namesOk_short {ts : List UInt64} (h : okS (ts.length + 1) ts = true) : namesOk ts = true := okS_okT _ _ h

end NameSpec
