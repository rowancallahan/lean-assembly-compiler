-- uses: Cell Print
/-! ## Texts in a buffer of fixed size (lib/Heap.lean)
`Str h i e l`: the numbers i .. e - 1 of `h` are the bytes `l`. `Keep h h' a b`: only the numbers a .. b - 1 are different. -/
def Str (h : Buf) (i e : UInt64) (l : List UInt8) : Prop := i.toNat + l.length = e.toNat ∧ e.toNat ≤ h.length ∧ ∀ (k : Nat) (hk : k < l.length), h.getD (i.toNat + k) 0 = l[k].toUInt64
def Keep (h h' : Buf) (a b : Nat) : Prop := h'.length = h.length ∧ ∀ (i : Nat), i < a ∨ b ≤ i → h'.getD i 0 = h.getD i 0
theorem Keep.refl (h : Buf) (a b : Nat) : Keep h h a b := ⟨rfl, fun _ _ => rfl⟩
theorem Keep.trans {h h' h'' : Buf} {a b c d : Nat} (k : Keep h h' a b) (k' : Keep h' h'' c d) : Keep h h'' (min a c) (max b d) :=
  ⟨k'.1.trans k.1, fun i hi => (k'.2 i (by omega)).trans (k.2 i (by omega))⟩
theorem Keep.wide {h h' : Buf} {a b : Nat} (k : Keep h h' a b) (c d : Nat) (h1 : c ≤ a) (h2 : b ≤ d) : Keep h h' c d := ⟨k.1, fun i hi => k.2 i (by omega)⟩
theorem Keep.then {h h' h'' : Buf} {a b c : Nat} (k : Keep h h' a b) (k' : Keep h' h'' b c) (h1 : a ≤ b) (h2 : b ≤ c) : Keep h h'' a c := (k.trans k').wide _ _ (by omega) (by omega)
theorem Keep.get {h h' : Buf} {a b : Nat} (k : Keep h h' a b) (i : UInt64) (hi : i.toNat < a ∨ b ≤ i.toNat) : bget h' i = bget h i := k.2 _ hi
theorem Keep.str {h h' : Buf} {a b : Nat} (k : Keep h h' a b) {i e l} (s : Str h i e l) (q : e.toNat ≤ a ∨ b ≤ i.toNat) : Str h' i e l :=
  ⟨s.1, by rw [k.1]; exact s.2.1, fun j hj => by rw [k.2 _ (by have := s.1; omega)]; exact s.2.2 j hj⟩
theorem Str.le {h i e l} (s : Str h i e l) : i.toNat + l.length = e.toNat ∧ e.toNat ≤ h.length := ⟨s.1, s.2.1⟩
theorem Str.nil {h i e} (s : Str h i e []) : i = e ∧ ¬ i < e := by have : i = e := UInt64.toNat_inj.1 (by simpa using s.1); exact ⟨this, by rw [this, lt64]; omega⟩
theorem Str.empty {h : Buf} {i : UInt64} (q : i.toNat ≤ h.length) : Str h i i [] := ⟨rfl, q, fun _ hk => absurd hk (by simp)⟩
theorem Str.get {h i e l} (s : Str h i e l) (j : UInt64) (k : Nat) (hk : k < l.length) (hj : j.toNat = i.toNat + k) : bget h j = l[k].toUInt64 := by rw [← s.2.2 k hk, ← hj]; rfl
theorem suc64 (i e : UInt64) (h : i.toNat < e.toNat) : (i + 1).toNat = i.toNat + 1 := by have := UInt64.toNat_lt e; rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
theorem Str.cons {h i e c l} (s : Str h i e (c :: l)) : i < e ∧ bget h i = c.toUInt64 ∧ Str h (i + 1) e l ∧ (i + 1).toNat = i.toNat + 1 := by
  have h1 := s.1; simp only [List.length_cons] at h1
  have e1 := suc64 i e (by omega)
  refine ⟨(lt64 _ _).2 (by omega), s.get i 0 (by simp) rfl, ⟨by omega, s.2.1, fun k hk => ?_⟩, e1⟩
  have := s.2.2 (k + 1) (by simpa using hk); rw [e1, show i.toNat + 1 + k = i.toNat + (k + 1) by omega, this]; rfl
theorem Str.append {h i e a b} (s : Str h i e (a ++ b)) : ∃ k, Str h i k a ∧ Str h k e b := by
  obtain ⟨h1, h2, h3⟩ := s; simp only [List.length_append] at h1 h3
  have := UInt64.toNat_lt e
  have hk : (UInt64.ofNat (i.toNat + a.length)).toNat = i.toNat + a.length := by rw [UInt64.toNat_ofNat']; omega
  refine ⟨_, ⟨hk.symm, by omega, fun k q => ?_⟩, ⟨by omega, h2, fun k q => ?_⟩⟩
  · rw [h3 k (by omega), List.getElem_append_left q]
  · rw [hk, show i.toNat + a.length + k = i.toNat + (a.length + k) by omega, h3 _ (by omega), List.getElem_append_right (by omega)]; simp
theorem Str.join {h i k e a b} (s : Str h i k a) (s' : Str h k e b) : Str h i e (a ++ b) := by
  have h1 := s.1; have h2 := s'.1
  refine ⟨by simp; omega, s'.2.1, fun j hj => ?_⟩
  simp at hj; by_cases q : j < a.length
  · rw [s.2.2 j q, List.getElem_append_left q]
  · rw [show i.toNat + j = k.toNat + (j - a.length) by omega, s'.2.2 _ (by omega), List.getElem_append_right (by omega)]
theorem Str.unique {h i e a b} (s : Str h i e a) (s' : Str h i e b) : a = b := by
  have h1 := s.1; have h2 := s'.1
  refine List.ext_getElem (by omega) fun k p q => ?_
  have := (s.2.2 k p).symm.trans (s'.2.2 k q); rwa [u64_eq] at this
theorem Str.of_eq {h i e a b} (s : Str h i e a) (q : a = b) : Str h i e b := q ▸ s
theorem Str.len {h i e l} (s : Str h i e l) : (e - i).toNat = l.length := by have := s.1; rw [sub_nat _ _ (by omega)]; omega
theorem Str.one {h : Buf} {i : UInt64} (c : UInt8) (q : i.toNat < h.length) (hh : h.length < 2 ^ 32) (g : bget h i = c.toUInt64) : Str h i (i + 1) [c] :=
  ⟨by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl, by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; exact q, fun k hk => by simp at hk; subst hk; exact g⟩
/-- a piece from place a to place b of a text -/
theorem Str.piece {h i e l} (s : Str h i e l) (p q : UInt64) (a b : Nat) (hp : p.toNat = i.toNat + a) (hq : q.toNat = i.toNat + b) (h1 : a ≤ b) (h2 : b ≤ l.length) : Str h p q ((l.drop a).take (b - a)) := by
  have h3 := s.1
  refine ⟨by simp; omega, by have := s.2.1; omega, fun k hk => ?_⟩
  simp at hk; rw [hp, show i.toNat + a + k = i.toNat + (a + k) by omega, s.2.2 _ (by omega)]; simp
/-! ### Writing -/
theorem bset_get (h : Buf) (i c : UInt64) (hi : i.toNat < h.length) : bget (bset h i c) i = c := by unfold bget bset; simp [List.getD_eq_getElem?_getD, hi]
theorem bset_keep (h : Buf) (i c : UInt64) : Keep h (bset h i c) i.toNat (i.toNat + 1) := by
  refine ⟨by simp [bset], fun k hk => ?_⟩
  unfold bset; simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_set_ne (by omega)]
theorem bset_len (h : Buf) (i c : UInt64) : (bset h i c).length = h.length := by simp [bset]
/-- one more byte at t behind the text s .. t - 1 -/
theorem Str.push {h s t l} (q : Str h s t l) (c : UInt8) (ht : t.toNat < h.length) (hh : h.length < 2 ^ 32) : Str (bset h t c.toUInt64) s (t + 1) (l ++ [c]) := by
  have k := bset_keep h t c.toUInt64
  exact (k.str q (.inl (Nat.le_refl _))).join (Str.one c (by rw [bset_len]; exact ht) (by rw [bset_len]; exact hh) (bset_get h t _ ht))
/-- the copy of a text stands at t, if it is below t or behind the copy -/
theorem again_eq (l : List UInt8) : ∀ (n : Nat) (p e t : UInt64) (h : Buf), Str h p e l → l.length ≤ n → h.length < 2 ^ 32 → t.toNat + l.length ≤ h.length → (e.toNat ≤ t.toNat ∨ t.toNat + l.length ≤ p.toNat) → ∀ u : UInt64, u.toNat = t.toNat + l.length →
    Str (again n p e t h) t u l ∧ Keep h (again n p e t h) t.toNat u.toNat := by
  induction l with
  | nil =>
    intro n p e t h s _ _ ht _ u hu
    have : again n p e t h = h := by cases n <;> simp [again, s.nil.2]
    have hu : u = t := UInt64.toNat_inj.1 (by simpa using hu)
    rw [this, hu]; exact ⟨Str.empty (by simpa using ht), Keep.refl _ _ _⟩
  | cons c l ih =>
    intro n p e t h s hn hh ht q u hu
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    obtain ⟨h1, h2, h3, h4⟩ := s.cons
    have l1 := s.le; simp only [List.length_cons] at l1 hn ht q hu
    rw [again, if_pos h1, h2]
    have t1 : (t + 1).toNat = t.toNat + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
    have k0 := bset_keep h t c.toUInt64
    obtain ⟨r1, r2⟩ := ih n (p + 1) e (t + 1) _ (k0.str h3 (by omega)) (by omega) (by rw [bset_len]; exact hh) (by rw [bset_len, t1]; omega) (by rw [t1]; omega) u (by omega)
    rw [t1] at r2
    refine ⟨(Str.one c (by rw [r2.1, bset_len]; omega) (by rw [r2.1, bset_len]; exact hh) ?_).join r1, k0.then r2 (by omega) (by omega)⟩
    rw [r2.get t (.inl (by omega))]; exact bset_get _ _ _ (by omega)
theorem loadAt_eq {x : List UInt8} (l : List UInt8) : ∀ (n : Nat) (i e t : UInt64) (h : Buf), Seg x i e l → l.length ≤ n → h.length < 2 ^ 32 → t.toNat + l.length ≤ h.length → ∀ u : UInt64, u.toNat = t.toNat + l.length →
    Str (loadAt n x i e t h) t u l ∧ Keep h (loadAt n x i e t h) t.toNat u.toNat := by
  induction l with
  | nil =>
    intro n p e t h s _ _ ht u hu
    have : loadAt n x p e t h = h := by cases n <;> simp [loadAt, s.nil]
    have hu : u = t := UInt64.toNat_inj.1 (by simpa using hu)
    rw [this, hu]; exact ⟨Str.empty (by simpa using ht), Keep.refl _ _ _⟩
  | cons c l ih =>
    intro n p e t h s hn hh ht u hu
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    obtain ⟨h1, h2, h3, h4⟩ := s.cons
    simp only [List.length_cons] at hn ht hu
    rw [loadAt, if_pos h1, h2]
    have t1 : (t + 1).toNat = t.toNat + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
    have k0 := bset_keep h t c.toUInt64
    obtain ⟨r1, r2⟩ := ih n (p + 1) e (t + 1) (bset h t c.toUInt64) h3 (by omega) (by rw [bset_len]; exact hh) (by rw [bset_len, t1]; omega) u (by omega)
    rw [t1] at r2
    refine ⟨(Str.one c (by rw [r2.1, bset_len]; omega) (by rw [r2.1, bset_len]; exact hh) ?_).join r1, k0.then r2 (by omega) (by omega)⟩
    rw [r2.get t (.inl (by omega))]; exact bset_get _ _ _ (by omega)
theorem digits_upto (n k : Nat) (h : k < 10 ^ (n + 1)) : (digits k).length ≤ n + 1 := by
  induction n generalizing k with
  | zero => rw [digits, if_pos (by simpa using h)]; simp
  | succ n ih =>
    rw [digits]; split
    · simp
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have := ih (k / 10) (Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h; exact h)); omega
theorem digitsAt_eq (n : Nat) : ∀ (k t : UInt64) (h : Buf), k.toNat < 10 ^ (n + 1) → h.length < 2 ^ 32 → t.toNat + (n + 1) ≤ h.length →
    Str (digitsAt (n + 1) k t h).h t (digitsAt (n + 1) k t h).t (digits k.toNat) ∧ Keep h (digitsAt (n + 1) k t h).h t.toNat (digitsAt (n + 1) k t h).t.toNat := by
  induction n with
  | zero =>
    intro k t h hk hh ht
    have h10 : k < 10 := by rw [lt64]; simpa using hk
    rw [digitsAt, if_pos h10, digits, if_pos (by simpa using hk)]
    have e : (48 + k : UInt64) = (48 + k.toNat).toUInt8.toUInt64 := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add]; simp at hk ⊢; omega)
    simp only; rw [e]
    have := (Str.empty (h := h) (i := t) (by omega)).push (48 + k.toNat).toUInt8 (by omega) hh
    refine ⟨by simpa using this, (bset_keep _ _ _).wide _ _ (Nat.le_refl _) (by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; exact Nat.le_refl _)⟩
  | succ n ih =>
    intro k t h hk hh ht
    by_cases q : k < 10
    · have q' : k.toNat < 10 := by simpa [lt64] using q
      rw [digitsAt, if_pos q, digits, if_pos q']
      have e : (48 + k : UInt64) = (48 + k.toNat).toUInt8.toUInt64 := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add]; simp at q' ⊢; omega)
      simp only; rw [e]
      have := (Str.empty (h := h) (i := t) (by omega)).push (48 + k.toNat).toUInt8 (by omega) hh
      refine ⟨by simpa using this, (bset_keep _ _ _).wide _ _ (Nat.le_refl _) (by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; exact Nat.le_refl _)⟩
    · have q' : ¬ k.toNat < 10 := by simpa [lt64] using q
      have kd : (k / 10).toNat = k.toNat / 10 := by rw [UInt64.toNat_div]; rfl
      have small : (k / 10).toNat < 10 ^ (n + 1) := by rw [kd]; exact Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at hk; exact hk)
      obtain ⟨r1, r2⟩ := ih (k / 10) t h small hh (by omega)
      rw [digitsAt, if_neg q]
      generalize digitsAt (n + 1) (k / 10) t h = r at r1 r2
      rw [digits, if_neg q', ← kd]
      have e : (48 + k % 10 : UInt64) = (48 + k.toNat % 10).toUInt8.toUInt64 := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, UInt64.toNat_mod]; simp; omega)
      simp only; rw [e]
      have l1 := r1.le; have l2 := digits_upto n _ small
      have := r1.push (48 + k.toNat % 10).toUInt8 (by rw [r2.1]; omega) (by rw [r2.1]; exact hh)
      refine ⟨this, r2.then ((bset_keep _ _ _).wide _ _ (Nat.le_refl _) ?_) (by omega) (by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; rw [r2.1] at l1; omega)]; omega)⟩
      rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; rw [r2.1] at l1; omega)]; exact Nat.le_refl _
/-! ### Reading -/
/-- the loops that pass over bytes with a property end where `takeWhile` ends -/
theorem Str.span {h i e l} (s : Str h i e l) (f : UInt8 → Bool) : ∃ j, Str h i j (l.takeWhile f) ∧ Str h j e (l.dropWhile f) := (s.of_eq (List.takeWhile_append_dropWhile (p := f)).symm).append
theorem passing {h : Buf} {e : UInt64} (f : UInt8 → Bool) (g : Nat → UInt64 → UInt64) (g0 : ∀ i, g 0 i = i)
    (stop : ∀ n i, ¬ i < e → g (n + 1) i = i) (on : ∀ n i c, i < e → bget h i = c.toUInt64 → g (n + 1) i = if f c then g n (i + 1) else i) (l : List UInt8) :
    ∀ (n : Nat) (i : UInt64), Str h i e l → l.length ≤ n → Str h i (g n i) (l.takeWhile f) ∧ Str h (g n i) e (l.dropWhile f) := by
  induction l with
  | nil =>
    intro n i s _
    have : g n i = i := by cases n with | zero => exact g0 i | succ n => exact stop n i s.nil.2
    rw [this]; exact ⟨Str.empty (by have := s.le; simp at this; omega), s⟩
  | cons c l ih =>
    intro n i s hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    obtain ⟨h1, h2, h3, h4⟩ := s.cons
    rw [on n i c h1 h2, List.takeWhile_cons, List.dropWhile_cons]
    cases q : f c
    · exact ⟨Str.empty (by have := s.le; simp at this; omega), s⟩
    · obtain ⟨r1, r2⟩ := ih n (i + 1) h3 (by simpa using hn)
      refine ⟨?_, r2⟩
      have s1 : Str h i (i + 1) [c] := ⟨by simp [h4], by have := h3.le; omega, fun k hk => by simp at hk; subst hk; exact s.2.2 0 (by simp)⟩
      exact s1.join r1
theorem orderAt_eq (a : List UInt8) : ∀ (b : List UInt8) (n : Nat) (h : Buf) (i e j f : UInt64), Str h i e a → Str h j f b → a.length < n →
    orderAt n h i e j f = match orderText a b with | .lt => 0 | .eq => 1 | .gt => 2 := by
  induction a with
  | nil =>
    intro b n h i e j f s s' hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [orderAt, if_neg s.nil.2]
    cases b with
    | nil => rw [if_neg s'.nil.2, orderText]
    | cons d b => rw [if_pos s'.cons.1, orderText]; intro q; cases q
  | cons c a ih =>
    intro b n h i e j f s s' hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨h1, h2, h3, _⟩ := s.cons
    rw [orderAt, if_pos h1]
    cases b with
    | nil => rw [if_neg s'.nil.2, orderText]; intro q; cases q
    | cons d b =>
      obtain ⟨g1, g2, g3, _⟩ := s'.cons
      rw [if_pos g1, h2, g2]; simp only [lt8, orderText]
      by_cases q : c < d
      · rw [if_pos q, if_pos q]
      · rw [if_neg q, if_neg q]; by_cases q' : d < c
        · rw [if_pos q', if_pos q']
        · rw [if_neg q', if_neg q']; exact ih b n h _ _ _ _ h3 g3 (by simpa using hn)
theorem orderText_eq (a : List UInt8) : ∀ b, orderText a b = .eq ↔ a = b := by
  induction a with
  | nil => intro b; cases b <;> simp [orderText]
  | cons c a ih =>
    intro b; cases b with
    | nil => simp [orderText]
    | cons d b =>
      rw [orderText]; by_cases q : c < d
      · rw [if_pos q]; simp; intro r; subst r; exact absurd q (UInt8.lt_irrefl _)
      · rw [if_neg q]; by_cases q' : d < c
        · rw [if_pos q']; simp; intro r; subst r; exact absurd q' (UInt8.lt_irrefl _)
        · rw [if_neg q', ih]; have : c = d := UInt8.le_antisymm (UInt8.not_lt.1 q') (UInt8.not_lt.1 q); simp [this]
theorem equalAt_eq {h i e j f a b} (s : Str h i e a) (s' : Str h j f b) (hh : h.length < 2 ^ 32) : equalAt h i e j f = if a = b then 1 else 0 := by
  have l1 := s.le
  rw [equalAt, orderAt_eq a b _ h i e j f s s' (by omega)]
  by_cases q : a = b
  · subst q; rw [(orderText_eq a a).2 rfl, if_pos (by simp only [Bool.and_eq_true, beq_iff_eq, and_true]; exact UInt64.toNat_inj.1 (by rw [s.len, s'.len])), if_pos rfl]
  · have : orderText a b ≠ .eq := fun r => q ((orderText_eq a b).1 r)
    rw [if_neg q, if_neg]; cases r : orderText a b <;> simp_all
