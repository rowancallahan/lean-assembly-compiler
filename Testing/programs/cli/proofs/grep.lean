/-! ## What the output should be, in plain lists -/
/-- The lines of a text; `l` is the part of the current line already read. A last line without a newline counts if it is not empty. -/
def linesOf (l : List UInt8) : List UInt8 → List (List UInt8)
  | [] => if l = [] then [] else [l]
  | b :: t => if b = 10 then l :: linesOf [] t else linesOf (l ++ [b]) t
/-- `w` stands somewhere in `l` -/
def has (w : List UInt8) : List UInt8 → Bool
  | [] => w.isPrefixOf []
  | b :: t => w.isPrefixOf (b :: t) || has w t
theorem has_iff (w l : List UInt8) : has w l = true ↔ ∃ a c, l = a ++ w ++ c := by
  induction l with
  | nil =>
    rw [has, List.isPrefixOf_iff_prefix]
    exact ⟨fun ⟨c, h⟩ => ⟨[], c, by simpa using h.symm⟩, fun ⟨a, c, h⟩ => by simp at h; exact ⟨[], by simp [h.2.1]⟩⟩
  | cons b t ih =>
    rw [has, Bool.or_eq_true, List.isPrefixOf_iff_prefix, ih]
    constructor
    · rintro (⟨c, h⟩ | ⟨a, c, h⟩)
      · exact ⟨[], c, by simpa using h.symm⟩
      · exact ⟨b :: a, c, by simp [h]⟩
    · rintro ⟨a, c, h⟩
      cases a with
      | nil => exact .inl ⟨c, by simpa using h.symm⟩
      | cons b' a => simp at h; exact .inr ⟨a, c, by simp [h.2]⟩

/-! ## One pass that looks at every position -/
def scan (w l : List UInt8) (f : Bool) : List UInt8 → List UInt8
  | [] => if l = [] then [] else if f || w.isPrefixOf [] then l ++ [10] else []
  | b :: t =>
    if b = 10 then (if f || w.isPrefixOf (b :: t) then l ++ [10] else []) ++ scan w [] false t
    else scan w (l ++ [b]) (f || w.isPrefixOf (b :: t)) t
/-- a word without a newline that starts in `l` and goes on into the next line has ended before the newline -/
theorem cut (w c t : List UInt8) (hw : 10 ∉ w) (h : w <+: c ++ 10 :: t) : w <+: c := by
  induction c generalizing w with
  | nil =>
    cases w with
    | nil => exact List.nil_prefix
    | cons a w => simp [List.cons_prefix_cons] at h; exact absurd h.1.symm (by simp at hw; exact hw.1)
  | cons b c ih =>
    cases w with
    | nil => exact List.nil_prefix
    | cons a w =>
      rw [List.cons_append, List.cons_prefix_cons] at h
      exact List.cons_prefix_cons.2 ⟨h.1, ih w (by simp at hw; exact hw.2) h.2⟩
theorem found (w l r : List UInt8) (hw : 10 ∉ w) (hr : r = [] ∨ ∃ t, r = 10 :: t) (f : Bool)
    (hf : f = true ↔ ∃ a c, l = a ++ c ∧ c ≠ [] ∧ w <+: c ++ r) : (f || w.isPrefixOf r) = has w l := by
  have hc : ∀ c, w <+: c ++ r → w <+: c := fun c h => by
    rcases hr with rfl | ⟨t, rfl⟩
    · simpa using h
    · exact cut w c t hw h
  rw [Bool.eq_iff_iff, has_iff, Bool.or_eq_true, hf, List.isPrefixOf_iff_prefix]
  constructor
  · rintro (⟨a, c, e, _, h⟩ | h)
    · obtain ⟨d, h⟩ := hc c h; exact ⟨a, d, by rw [e, ← h, List.append_assoc]⟩
    · have h0 := hc [] (by simpa using h); exact ⟨l, [], by simp [List.prefix_nil.1 h0]⟩
  · rintro ⟨a, d, e⟩
    by_cases h0 : w ++ d = []
    · simp at h0; exact .inr (by rw [h0.1]; exact List.nil_prefix)
    · exact .inl ⟨a, w ++ d, by rw [e, List.append_assoc], h0, by rw [List.append_assoc]; exact List.prefix_append _ _⟩
theorem scan_eq (w : List UInt8) (hw : 10 ∉ w) (r : List UInt8) : ∀ (l : List UInt8) (f : Bool), (f = true ↔ ∃ a c, l = a ++ c ∧ c ≠ [] ∧ w <+: c ++ r) →
    scan w l f r = ((linesOf l r).filter (has w)).flatMap (· ++ [10]) := by
  induction r with
  | nil =>
    intro l f hf
    rw [scan, linesOf]
    by_cases hl : l = []
    · simp [hl]
    · rw [if_neg hl, if_neg hl, found w l [] hw (.inl rfl) f hf]
      cases h : has w l <;> simp [h]
  | cons b t ih =>
    intro l f hf
    rw [scan, linesOf]
    by_cases hb : b = 10
    · subst hb
      rw [if_pos rfl, if_pos rfl, found w l _ hw (.inr ⟨t, rfl⟩) f hf, ih [] false (by simp)]
      cases h : has w l <;> simp [h]
    · rw [if_neg hb, if_neg hb]
      refine ih _ _ ?_
      rw [Bool.or_eq_true, hf, List.isPrefixOf_iff_prefix]
      constructor
      · rintro (⟨a, c, e, _, h⟩ | h)
        · exact ⟨a, c ++ [b], by rw [e, List.append_assoc], by simp, by simpa using h⟩
        · exact ⟨l, [b], rfl, by simp, h⟩
      · rintro ⟨a, c, e, hc, h⟩
        rcases List.eq_nil_or_concat c with rfl | ⟨c', b', rfl⟩
        · exact absurd rfl hc
        · rw [List.concat_eq_append, ← List.append_assoc] at e
          obtain ⟨e1, e2⟩ := List.append_inj' e rfl
          have e2 : b = b' := by simpa using e2
          subst e2
          rw [List.concat_eq_append, List.append_assoc] at h
          by_cases hc' : c' = []
          · subst hc'; exact .inr h
          · exact .inl ⟨a, c', e1, hc', h⟩

/-! ## The program does that pass -/
theorem u64_eq (a b : UInt8) : (a.toUInt64 = b.toUInt64) ↔ a = b := ⟨fun e => by have := congrArg UInt64.toUInt8 e; rwa [u8, u8] at this, fun e => by rw [e]⟩
section
variable (w s x : List UInt8) (h0 : 0 ∉ w) (hx : x = w ++ 0 :: s) (hl : x.length < 2 ^ 64)
include h0 hx hl
theorem word_end (i : UInt64) (hi : i.toNat ≤ w.length) : (rd x i = 0) ↔ i.toNat = w.length := by
  have hi' : i.toNat < x.length := by rw [hx]; simp; omega
  rw [rd_at x i hi', show (0 : UInt64) = (0 : UInt8).toUInt64 from rfl, u64_eq]
  subst hx
  by_cases h : i.toNat < w.length
  · rw [List.getElem_append_left h]; exact ⟨fun e => absurd (e ▸ List.getElem_mem h) h0, fun e => by omega⟩
  · have : i.toNat = w.length := by omega
    simp [this]
theorem wd_eq (n : Nat) : ∀ i : UInt64, i.toNat ≤ w.length → w.length ≤ i.toNat + n → (wd n x i).toNat = w.length := by
  have hw : w.length < x.length := by rw [hx]; simp
  induction n with
  | zero => intro i h1 h2; rw [wd]; omega
  | succ n ih =>
    intro i h1 h2
    rw [wd]
    by_cases h : i.toNat = w.length
    · rw [if_pos (by simpa using (word_end w s x h0 hx hl i h1).2 h), h]
    · rw [if_neg (by simpa using fun q => h ((word_end w s x h0 hx hl i h1).1 q))]
      have e := suc x i (by omega) hl
      exact ih _ (by omega) (by omega)
theorem hit_eq (n : Nat) : ∀ i j : UInt64, i.toNat ≤ w.length → w.length < i.toNat + n → j.toNat ≤ x.length →
    hit n x i j = if (w.drop i.toNat).isPrefixOf (x.drop j.toNat) then 1 else 0 := by
  have hw : w.length < x.length := by rw [hx]; simp
  induction n with
  | zero => intro i j h1 h2; omega
  | succ n ih =>
    intro i j h1 h2 h3
    rw [hit]
    by_cases h : i.toNat = w.length
    · rw [if_pos (by simpa using (word_end w s x h0 hx hl i h1).2 h), h, List.drop_length]; rfl
    · rw [if_neg (by simpa using fun q => h ((word_end w s x h0 hx hl i h1).1 q))]
      have hi : i.toNat < w.length := by omega
      have hwi : w.drop i.toNat = w[i.toNat] :: w.drop (i + 1).toNat := by rw [suc x i (by omega) hl]; exact List.drop_eq_getElem_cons hi
      have e := suc x i (by omega) hl
      by_cases hj : j.toNat < x.length
      · have hg : x[i.toNat]'(by omega) = w[i.toNat] := by subst hx; exact List.getElem_append_left hi
        rw [if_pos ((lt_len x j hl).2 hj), rd_at x i (by omega), rd_at x j hj, hg, hwi, drop_at x j hj hl, List.isPrefixOf_cons_cons]
        by_cases hb : w[i.toNat] = x[j.toNat]
        · have ej := suc x j hj hl
          rw [ih _ _ (by omega) (by omega) (by omega), hb]; simp
        · rw [if_neg (by simpa using fun q => hb ((u64_eq _ _).1 q))]; simp [hb]
      · rw [if_neg (fun q => hj ((lt_len x j hl).1 q)), hwi, List.drop_eq_nil_of_le (show x.length ≤ j.toNat by omega)]; rfl
end
theorem cp_eq (n : Nat) (x : List UInt8) (hx : x.length < 2 ^ 64) : ∀ (i e : UInt64) (o : List UInt8), e.toNat ≤ x.length → e.toNat ≤ i.toNat + n →
    cp n x i e o = o ++ (x.drop i.toNat).take (e.toNat - i.toNat) := by
  induction n with
  | zero => intro i e o _ h; rw [cp, show e.toNat - i.toNat = 0 by omega]; simp
  | succ n ih =>
    intro i e o h1 h2
    rw [cp]
    by_cases h : i.toNat < e.toNat
    · have q := suc x i (by omega) hx
      rw [if_pos (UInt64.lt_iff_toNat_lt.2 h), ih _ _ _ h1 (by omega), rd_at x i (by omega), drop_at x i (by omega) hx, put, u8,
        show e.toNat - i.toNat = (e.toNat - (i + 1).toNat) + 1 by omega, List.take_succ_cons, List.append_assoc]; rfl
    · rw [if_neg (fun q => h (UInt64.lt_iff_toNat_lt.1 q)), show e.toNat - i.toNat = 0 by omega]; simp
def num (f : Bool) : UInt64 := if f then 1 else 0
theorem go_eq (w s x : List UInt8) (h0 : 0 ∉ w) (hx : x = w ++ 0 :: s) (hl : x.length < 2 ^ 64) (n : Nat) : ∀ (a i : UInt64) (f : Bool) (o : List UInt8),
    a.toNat ≤ i.toNat → i.toNat ≤ x.length → x.length < i.toNat + n →
    go n x a i (num f) o = o ++ scan w ((x.drop a.toNat).take (i.toNat - a.toNat)) f (x.drop i.toNat) := by
  have hw : w.length < x.length := by rw [hx]; simp
  induction n with
  | zero => intro a i f o h1 h2 h3; omega
  | succ n ih =>
    intro a i f o h1 h2 h3
    have hg : (if num f == 1 then 1 else hit (len' x) x 0 i) = num (f || w.isPrefixOf (x.drop i.toNat)) := by
      rw [hit_eq w s x h0 hx hl _ 0 i (by simp) (by simp [len']; exact hw) h2]
      cases f <;> cases h : w.isPrefixOf (x.drop i.toNat) <;> simp [num, h]
    have hc : cp (len' x) x a i o = o ++ (x.drop a.toNat).take (i.toNat - a.toNat) := cp_eq _ x hl a i o h2 (by simp [len']; omega)
    rw [go]; simp only [hg, hc]
    by_cases hi : i.toNat < x.length
    · have e := suc x i hi hl
      rw [if_pos ((lt_len x i hl).2 hi), rd_at x i hi, drop_at x i hi hl, scan]
      by_cases hb : x[i.toNat] = 10
      · rw [if_pos (by rw [hb]; rfl), if_pos hb]
        have z : ∀ o', go n x (i + 1) (i + 1) 0 o' = o' ++ scan w [] false (x.drop (i + 1).toNat) := fun o' => by
          have := ih (i + 1) (i + 1) false o' (Nat.le_refl _) (by omega) (by omega); simpa [num] using this
        rw [z, z]
        cases f || w.isPrefixOf (x[i.toNat] :: x.drop (i + 1).toNat) <;> simp [num, put]
      · rw [if_neg (by simpa using fun q => hb ((u64_eq _ 10).1 q)), if_neg hb, ih _ _ _ _ (by omega) (by omega) (by omega)]
        congr 2
        rw [e, show i.toNat + 1 - a.toNat = (i.toNat - a.toNat) + 1 by omega, List.take_succ_eq_append_getElem (by simp; omega)]
        simp [show a.toNat + (i.toNat - a.toNat) = i.toNat by omega]
    · rw [if_neg (fun q => hi ((lt_len x i hl).1 q)), List.drop_eq_nil_of_le (show x.length ≤ i.toNat by omega), scan]
      by_cases ha : a.toNat < i.toNat
      · have hne : (x.drop a.toNat).take (i.toNat - a.toNat) ≠ [] := fun q => by have := congrArg List.length q; simp only [List.length_take, List.length_drop, List.length_nil] at this; omega
        rw [if_pos (UInt64.lt_iff_toNat_lt.2 ha), if_neg hne]
        cases f || w.isPrefixOf [] <;> simp [num, put]
      · rw [if_neg (fun q => ha (UInt64.lt_iff_toNat_lt.1 q)), show i.toNat - a.toNat = 0 by omega]; simp
/-- **`grep w` prints exactly the lines that contain `w`, in order, each with a newline.** (The input block is the word, a 0 byte and then the text; the word has no 0 byte and no newline.) -/
theorem grep_lines (w s : List UInt8) (h0 : 0 ∉ w) (hn : 10 ∉ w) (hl : (w ++ 0 :: s).length < 2 ^ 64) :
    m (w ++ 0 :: s) = ((linesOf [] s).filter (has w)).flatMap (· ++ [10]) := by
  have hw : (wd (len' (w ++ 0 :: s)) (w ++ 0 :: s) 0).toNat = w.length := wd_eq w s _ h0 rfl hl _ 0 (by simp) (by simp [len'])
  have h1 : (wd (len' (w ++ 0 :: s)) (w ++ 0 :: s) 0 + 1).toNat = w.length + 1 := by rw [UInt64.toNat_add, hw]; simp only [UInt64.reduceToNat]; simp at hl; omega
  have := go_eq w s _ h0 rfl hl (len' (w ++ 0 :: s)) _ _ false [] (Nat.le_refl _) (by rw [h1]; simp) (by rw [h1]; simp [len'])
  rw [m]; simp only [num] at this; refine this.trans ?_
  rw [h1, Nat.sub_self, List.take_zero, List.nil_append, show (w ++ 0 :: s).drop (w.length + 1) = s by simp [← List.drop_drop], scan_eq w hn s [] false (by simp)]
