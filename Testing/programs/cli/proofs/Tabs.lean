-- uses: Text NumOpt
/-- a comma or a blank -/
def isSep (b : UInt8) : Bool := b == 44 || b == 32 || b == 9
def isDig (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
/-- the items of a list: what stands between the commas and blanks -/
def items : List UInt8 → List (List UInt8)
  | [] => []
  | b :: l => if isSep b then items l else (b :: l.takeWhile (fun c => !isSep c)) :: items (l.dropWhile (fun c => !isSep c))
termination_by l => l.length
decreasing_by
  · simp
  · simp; exact Nat.lt_succ_of_le (List.dropWhile_suffix _).length_le
/-- the number an item says; 65537 stands for all above 65536 -/
def valueFrom (v : Nat) (l : List UInt8) : Nat := l.foldl (fun v b => if 65536 < v * 10 + (b.toNat - 48) then 65537 else v * 10 + (b.toNat - 48)) v
/-- all items are numbers, ascending from above `p`, none above 65536 -/
def readStops (p : Nat) : List (List UInt8) → Option (List Nat)
  | [] => some []
  | a :: t => if a.all isDig ∧ p < valueFrom 0 a ∧ valueFrom 0 a ≤ 65536 then (readStops (valueFrom 0 a) t).map (valueFrom 0 a :: ·) else none
/-- the stops of a `-t` value: at least one number -/
def tabsOf (a : List UInt8) : Option (List Nat) := (readStops 0 (items a)).filter fun s => s ≠ []
/-- the next stop behind column `c`: one number stands for all its multiples -/
def stopOf (s : List Nat) (c : Nat) : Option Nat := match s with
  | [n] => some (c + (n - c % n))
  | _ => s.find? fun v => c < v
theorem sep_eq : ∀ b : UInt8, between b.toUInt64 = if isSep b then 1 else 0 := allBytes (by decide)
theorem dig_eq : ∀ b : UInt8, (decide (48 ≤ b.toUInt64) && decide (b.toUInt64 ≤ 57)) = isDig b := allBytes (by decide)
/-- the text from `i` up to the 0 byte at `e` -/
def Str (x : List UInt8) (i e : UInt64) (l : List UInt8) : Prop := Seg x i e l ∧ rd x e = 0 ∧ 0 ∉ l
theorem Str.nil {x i e} (h : Str x i e []) : rd x i = 0 := by rw [h.1.nil_eq]; exact h.2.1
theorem Str.cons {x i e b l} (h : Str x i e (b :: l)) : rd x i = b.toUInt64 ∧ b.toUInt64 ≠ 0 ∧ Str x (i + 1) e l := by
  obtain ⟨_, h2, h3, _⟩ := h.1.cons
  have z := h.2.2; simp at z
  have bz : b ≠ 0 := Ne.symm z.1
  exact ⟨h2, by rw [Ne, zero8]; exact bz, h3, h.2.1, z.2⟩
theorem nextItem_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64), Str x i e l → l.length ≤ n → Str x (nextItem n x i) e (l.dropWhile isSep) := by
  induction l with
  | nil =>
    intro n x i e h _
    cases n with
    | zero => exact h
    | succ n => rw [nextItem, if_neg (by rw [h.nil]; decide)]; exact h
  | cons b l ih =>
    intro n x i e h hn
    obtain ⟨g1, _, g3⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [nextItem, g1, sep_eq]
      by_cases q : isSep b
      · rw [if_pos (by simp [q]), List.dropWhile_cons_of_pos q]; exact ih n x _ e g3 (by simpa using hn)
      · rw [if_neg (by simp [q]), List.dropWhile_cons_of_neg q]; exact h
/-- the digits in front, and what is behind them -/
theorem itemEnd_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64), Str x i e l → l.length ≤ n →
    Seg x i (itemEnd n x i) (l.takeWhile isDig) ∧ Str x (itemEnd n x i) e (l.dropWhile isDig) := by
  induction l with
  | nil =>
    intro n x i e h _
    have : itemEnd n x i = i := by
      cases n with
      | zero => rfl
      | succ n => rw [itemEnd, if_neg (by rw [h.nil]; decide)]
    rw [this]; exact ⟨Seg.none h.1.le.2.2 (by have := h.1.le; omega), h⟩
  | cons b l ih =>
    intro n x i e h hn
    obtain ⟨g1, _, g3⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [itemEnd, g1, dig_eq]
      by_cases q : isDig b
      · rw [if_pos q, List.takeWhile_cons_of_pos q, List.dropWhile_cons_of_pos q]
        obtain ⟨k1, k2⟩ := ih n x _ e g3 (by simpa using hn)
        obtain ⟨_, h2, h3, h4⟩ := h.1.cons
        refine ⟨?_, k2⟩
        have one : Seg x i (i + 1) [b] := by
          obtain ⟨j, j1, j2⟩ := (show Seg x i e ([b] ++ l) from h.1).append
          have : j = i + 1 := UInt64.toNat_inj.1 (by have := j1.le; simp at this; omega)
          rwa [this] at j1
        exact one.join k1
      · rw [if_neg q, List.takeWhile_cons_of_neg q, List.dropWhile_cons_of_neg q]
        exact ⟨Seg.none h.1.le.2.2 (by have := h.1.le; omega), h⟩
theorem itemValue_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i j v : UInt64), Seg x i j l → l.all isDig → l.length ≤ n → v.toNat ≤ 65537 →
    (itemValue n x i j v).toNat = valueFrom v.toNat l ∧ valueFrom v.toNat l ≤ 65537 := by
  induction l with
  | nil => intro n x i j v h _ _ hv; cases n <;> simp [itemValue, h.nil, valueFrom, hv]
  | cons b l ih =>
    intro n x i j v h hd hn hv
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    simp only [List.all_cons, Bool.and_eq_true] at hd
    cases n with
    | zero => simp at hn
    | succ n =>
      have b48 : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
        have := hd.1; simp only [isDig, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at this; simpa using this
      have e1 : (v * 10 + (b.toUInt64 - 48)).toNat = v.toNat * 10 + (b.toNat - 48) := by
        have s : (b.toUInt64 - 48).toNat = b.toNat - 48 := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
        rw [UInt64.toNat_add, UInt64.toNat_mul, s]; simp only [UInt64.reduceToNat]; omega
      have e2 : (if 65536 < v * 10 + (b.toUInt64 - 48) then 65537 else v * 10 + (b.toUInt64 - 48)).toNat
          = if 65536 < v.toNat * 10 + (b.toNat - 48) then 65537 else v.toNat * 10 + (b.toNat - 48) := by
        have c : (65536 < v * 10 + (b.toUInt64 - 48)) ↔ 65536 < v.toNat * 10 + (b.toNat - 48) := by rw [lt64, e1]; rfl
        by_cases q : 65536 < v.toNat * 10 + (b.toNat - 48)
        · rw [if_pos (c.2 q), if_pos q]; rfl
        · rw [if_neg (fun r => q (c.1 r)), if_neg q, e1]
      have := ih n x _ j (if 65536 < v * 10 + (b.toUInt64 - 48) then 65537 else v * 10 + (b.toUInt64 - 48)) h3 hd.2 (by simpa using hn) (by rw [e2]; split <;> omega)
      rw [e2] at this
      rw [itemValue, if_pos h1, h2]; exact this
/-- one item is a number if its digits reach to the next comma or blank -/
theorem item_split (b : UInt8) (l : List UInt8) (hb : ¬ isSep b) :
    let a := b :: l.takeWhile (fun c => !isSep c)
    let r := l.dropWhile (fun c => !isSep c)
    (a.all isDig → (b :: l).takeWhile isDig = a ∧ (b :: l).dropWhile isDig = r) ∧
    (¬ a.all isDig → (b :: l).takeWhile isDig = [] ∨ ∃ c t, (b :: l).dropWhile isDig = c :: t ∧ ¬ isSep c ∧ ¬ isDig c) := by
  intro a r
  have ds : ∀ c, isDig c → ¬ isSep c := by
    have : ∀ c : UInt8, isDig c = true → isSep c = false := allBytes (P := fun c => isDig c = true → isSep c = false) (by decide)
    intro c h; simp [this c h]
  have sd : ∀ c, isSep c → ¬ isDig c := fun c s d => ds c d s
  have key : ∀ l : List UInt8, ((l.takeWhile (fun c => !isSep c)).all isDig → l.takeWhile isDig = l.takeWhile (fun c => !isSep c) ∧ l.dropWhile isDig = l.dropWhile (fun c => !isSep c)) ∧
      (¬ (l.takeWhile (fun c => !isSep c)).all isDig → ∃ c t, l.dropWhile isDig = c :: t ∧ ¬ isSep c ∧ ¬ isDig c) := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      by_cases s : isSep c
      · simp [s, sd c s]
      · by_cases d : isDig c
        · rw [List.takeWhile_cons_of_pos (p := fun c => !isSep c) (by simpa using s), List.dropWhile_cons_of_pos (p := fun c => !isSep c) (by simpa using s),
            List.takeWhile_cons_of_pos d, List.dropWhile_cons_of_pos d, List.all_cons, d, Bool.true_and]
          exact ⟨fun h => ⟨by rw [(ih.1 h).1], (ih.1 h).2⟩, ih.2⟩
        · rw [List.takeWhile_cons_of_pos (p := fun c => !isSep c) (by simpa using s), List.dropWhile_cons_of_neg d, List.all_cons]
          exact ⟨fun h => absurd h (by simp [d]), fun _ => ⟨c, l, rfl, s, d⟩⟩
  constructor
  · intro h
    simp only [a, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨k1, k2⟩ := (key l).1 h.2
    exact ⟨by rw [List.takeWhile_cons_of_pos h.1, k1], by rw [List.dropWhile_cons_of_pos h.1, k2]⟩
  · intro h
    by_cases d : isDig b
    · refine .inr ?_
      rw [List.dropWhile_cons_of_pos d]
      exact (key l).2 (fun q => h (by simp only [a, List.all_cons, d, q, Bool.and_self]))
    · exact .inl (by rw [List.takeWhile_cons_of_neg d])
theorem items_drop (l : List UInt8) : items (l.dropWhile isSep) = items l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases q : isSep b
    · rw [List.dropWhile_cons_of_pos q, ih]; conv => rhs; rw [items, if_pos q]
    · rw [List.dropWhile_cons_of_neg q]
/-- the first item of a text, as the loops see it: none, or `a` from `p` to `j` and the others behind -/
theorem item_at {x i e l} (h : Str x i e l) :
    (items l = [] ∧ rd x (nextItem (len' x) x i) = 0) ∨
    ∃ a r p j, items l = a :: items r ∧ p = nextItem (len' x) x i ∧ j = itemEnd (len' x) x p ∧ rd x p ≠ 0 ∧ r.length < l.length ∧
      (if a.all isDig then Seg x p j a ∧ Str x j e r ∧ p ≠ j else (p = j ∨ ∃ e2, Str x j e e2 ∧ ∃ c t, e2 = c :: t ∧ ¬ isSep c ∧ ¬ isDig c)) := by
  have h1 := nextItem_eq l (len' x) x i e h h.1.fuel
  rw [← items_drop l]
  have len : (l.dropWhile isSep).length ≤ l.length := (List.dropWhile_suffix _).length_le
  have hd := List.head?_dropWhile_not isSep l
  generalize l.dropWhile isSep = m at h1 len hd ⊢
  generalize ep : nextItem (len' x) x i = p at h1 ⊢
  cases m with
  | nil => exact .inl ⟨by rw [items], h1.nil⟩
  | cons b m =>
    have hb : ¬ isSep b := by simpa using hd
    obtain ⟨g1, g2, _⟩ := h1.cons
    refine .inr ⟨b :: m.takeWhile (fun c => !isSep c), m.dropWhile (fun c => !isSep c), p, _, by rw [items, if_neg hb], rfl, rfl, by rw [g1]; exact g2, ?_, ?_⟩
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (List.dropWhile_suffix _).length_le) len
    obtain ⟨k1, k2⟩ := itemEnd_eq (b :: m) (len' x) x p e h1 h1.1.fuel
    obtain ⟨s1, s2⟩ := item_split b m hb
    by_cases q : (b :: m.takeWhile (fun c => !isSep c)).all isDig
    · rw [if_pos q]
      obtain ⟨t1, t2⟩ := s1 q
      rw [t1] at k1; rw [t2] at k2
      refine ⟨k1, k2, fun z => ?_⟩
      have := k1.le; rw [← z] at this; simp at this
    · rw [if_neg q]
      rcases s2 q with s2 | ⟨c, t, s2, s3, s4⟩
      · rw [s2] at k1; exact .inl k1.nil_eq
      · exact .inr ⟨_, k2, c, t, s2, s3, s4⟩
/-- a text that starts with neither is no item: the count is 0 -/
theorem stopCount_bad (n : Nat) (x : List UInt8) (j e p k : UInt64) (c : UInt8) (t : List UInt8) (h : Str x j e (c :: t)) (s : ¬ isSep c) (d : ¬ isDig c) : stopCount n x j p k = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨g1, g2, _⟩ := h.cons
    have a : nextItem (len' x) x j = j := by
      have := nextItem_eq (c :: t) (len' x) x j e h h.1.fuel
      rw [List.dropWhile_cons_of_neg s] at this
      exact UInt64.toNat_inj.1 (by have := this.1.le; have := h.1.le; omega)
    have b : itemEnd (len' x) x j = j := by
      have := (itemEnd_eq (c :: t) (len' x) x j e h h.1.fuel).1
      rw [List.takeWhile_cons_of_neg d] at this
      exact this.nil_eq.symm
    rw [stopCount]
    simp only [a, b, g1, beq_self_eq_true, if_true]
    rw [if_neg (by simpa using g2)]
theorem stopCount_eq (x : List UInt8) (e : UInt64) : ∀ (n : Nat) (i p k : UInt64) (l : List UInt8), Str x i e l → l.length < n → p.toNat ≤ 65536 → k.toNat + l.length < 2 ^ 33 →
    match readStops p.toNat (items l) with
    | some s => (stopCount n x i p k).toNat = k.toNat + s.length
    | none => stopCount n x i p k = 0 := by
  intro n
  induction n with
  | zero => intro i p k l _ h; omega
  | succ n ih =>
    intro i p k l h hn hp hk
    rcases item_at h with ⟨h1, h2⟩ | ⟨a, r, q, j, h1, h2, h3, h4, h5, h6⟩
    · rw [h1]; simp only [readStops, List.length_nil, Nat.add_zero]
      rw [stopCount]; simp only [h2, beq_self_eq_true, if_true]
    · rw [h1, readStops, stopCount]
      simp only [← h2, ← h3]
      rw [if_neg (show ¬ (rd x q == 0) = true by simpa using h4)]
      by_cases ad : a.all isDig
      · rw [if_pos ad] at h6
        obtain ⟨k1, k2, k3⟩ := h6
        have v := itemValue_eq a (len' x) x q j 0 k1 ad k1.fuel (by decide)
        simp only [UInt64.toNat_zero] at v
        have c1 : (itemValue (len' x) x q j 0 ≤ p) ↔ ¬ p.toNat < valueFrom 0 a := by rw [UInt64.le_iff_toNat_le, v.1]; omega
        have c2 : (65536 < itemValue (len' x) x q j 0) ↔ ¬ valueFrom 0 a ≤ 65536 := by
          rw [lt64, v.1]; simp only [UInt64.reduceToNat]; omega
        rw [if_neg (show ¬ (j == q) = true by simpa using Ne.symm k3)]
        by_cases good : p.toNat < valueFrom 0 a ∧ valueFrom 0 a ≤ 65536
        · rw [if_pos ⟨ad, good⟩, if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, c1, c2]; omega)]
          have := ih j (itemValue (len' x) x q j 0) (k + 1) r k2 (by omega) (by rw [v.1]; omega) (by rw [num_succ k (by omega)]; omega)
          rw [v.1, num_succ k (by omega)] at this
          cases hr : readStops (valueFrom 0 a) (items r) with
          | none => rw [hr] at this; simpa using this
          | some s => rw [hr] at this; simp only [Option.map_some, List.length_cons]; rw [this]; omega
        · rw [if_neg (fun z => good z.2), if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq, c1, c2]; omega)]
      · rw [if_neg ad] at h6
        rw [if_neg (fun z => ad z.1)]
        simp only []
        rcases h6 with h6 | ⟨e2, k1, c, t, rfl, k3, k4⟩
        · rw [if_pos (by simp [h6])]
        · split
          · rfl
          · split
            · rfl
            · exact stopCount_bad n x j e _ _ c t k1 k3 k4
theorem laterStop_eq (x : List UInt8) (e : UInt64) : ∀ (n : Nat) (i c : UInt64) (p : Nat) (l : List UInt8) (s : List Nat), Str x i e l → l.length < n → readStops p (items l) = some s →
    (laterStop n x i c).toNat = (s.find? fun v => c.toNat < v).getD 0 := by
  intro n
  induction n with
  | zero => intro i c p l s _ h; omega
  | succ n ih =>
    intro i c p l s h hn hs
    rcases item_at h with ⟨h1, h2⟩ | ⟨a, r, q, j, h1, h2, h3, h4, h5, h6⟩
    · rw [h1] at hs; simp only [readStops, Option.some.injEq] at hs; subst hs
      rw [laterStop]; simp only [h2, beq_self_eq_true, if_true]; rfl
    · rw [h1, readStops] at hs
      split at hs
      · rename_i good
        rw [if_pos good.1] at h6
        obtain ⟨k1, k2, k3⟩ := h6
        have v := itemValue_eq a (len' x) x q j 0 k1 good.1 k1.fuel (by decide)
        simp only [UInt64.toNat_zero] at v
        cases hr : readStops (valueFrom 0 a) (items r) with
        | none => rw [hr] at hs; simp at hs
        | some t =>
          rw [hr] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
          rw [laterStop]; simp only [← h2, ← h3]
          rw [if_neg (show ¬ (rd x q == 0) = true by simpa using h4)]
          have c1 : (c < itemValue (len' x) x q j 0) ↔ c.toNat < valueFrom 0 a := by rw [lt64, v.1]
          by_cases w : c.toNat < valueFrom 0 a
          · rw [if_pos (c1.2 w), List.find?_cons_of_pos (by simpa using w), v.1]; rfl
          · rw [if_neg (fun z => w (c1.1 z)), List.find?_cons_of_neg (by simpa using w)]
            exact ih j c _ r t k2 (by omega) hr
      · simp at hs
/-- the stops are ascending numbers between 1 and 65536 -/
theorem readStops_good (l : List (List UInt8)) : ∀ p s, readStops p l = some s → ∀ v ∈ s, p < v ∧ v ≤ 65536 := by
  induction l with
  | nil => intro p s h v hv; simp [readStops] at h; subst h; simp at hv
  | cons a l ih =>
    intro p s h v hv
    rw [readStops] at h
    split at h
    · rename_i good
      cases hr : readStops (valueFrom 0 a) l with
      | none => rw [hr] at h; simp at h
      | some t =>
        rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        rcases List.mem_cons.1 hv with rfl | hv
        · exact good.2
        · have := ih _ _ hr v hv; exact ⟨by omega, this.2⟩
    · simp at h
/-- what `t` and `p` of a program say about the stops `s` -/
def Stops (x : List UInt8) (t p : UInt64) (s : List Nat) : Prop :=
  (∃ n, s = [n] ∧ t.toNat = n ∧ 0 < n ∧ n ≤ 65536) ∨
  (t = 0 ∧ 0 < p.toNat ∧ s.length ≠ 1 ∧ (∀ v ∈ s, v ≤ 65536) ∧ ∃ e l, Str x p e l ∧ readStops 0 (items l) = some s)
theorem stopAfter_eq {x t p s} (h : Stops x t p s) (c : UInt64) (hc : c.toNat < 2 ^ 60) :
    (stopAfter x t p c).toNat = (stopOf s c.toNat).getD 0 ∧ ∀ v, stopOf s c.toNat = some v → c.toNat < v ∧ v ≤ c.toNat + 65536 := by
  rcases h with ⟨n, rfl, e, n0, n1⟩ | ⟨rfl, p0, one, le, e, l, h, hs⟩
  · have tz : ¬ t = 0 := fun q => by subst q; simp at e; omega
    have hm : (c % t).toNat = c.toNat % n := by rw [UInt64.toNat_mod, e]
    have hlt := Nat.mod_lt c.toNat n0
    have hs : (t - c % t).toNat = n - c.toNat % n := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hm, e]
    have ha : (c + (t - c % t)).toNat = c.toNat + (n - c.toNat % n) := by rw [UInt64.toNat_add, hs]; omega
    rw [stopAfter, if_neg (by simpa using tz), ha]
    exact ⟨rfl, fun v q => by simp only [stopOf, Option.some.injEq] at q; omega⟩
  · have eq : stopOf s c.toNat = s.find? fun v => c.toNat < v := by
      unfold stopOf; split
      · rename_i n; simp at one
      · rfl
    have fuel : l.length < len' x := by have := h.1.le; unfold len'; omega
    rw [stopAfter, if_pos (by rfl : ((0 : UInt64) == 0) = true), eq, laterStop_eq x e (len' x) p c 0 l s h fuel hs]
    refine ⟨rfl, fun v q => ⟨by simpa using List.find?_some q, ?_⟩⟩
    have := le v (List.mem_of_find?_eq_some q); omega
/-- `t` and `p` as `m` computes them from the place `v` of the option's value (0: not given) -/
def single (x : List UInt8) (v : UInt64) : UInt64 := if v == 0 then 8 else if stopCount (len' x) x v 0 0 == 1 then itemValue (len' x) x (nextItem (len' x) x v) (itemEnd (len' x) x (nextItem (len' x) x v)) 0 else 0
theorem stops_none (x : List UInt8) : Stops x (single x 0) 0 [8] := .inl ⟨8, rfl, rfl, by decide, by decide⟩
/-- a given value: the program refuses exactly what is no list, and then knows its stops -/
theorem stops_given {x : List UInt8} {v e : UInt64} {a : List UInt8} (h : Str x v e a) (v0 : 0 < v.toNat) (hx : x.length < 2 ^ 32) :
    match tabsOf a with
    | some s => stopCount (len' x) x v 0 0 ≠ 0 ∧ Stops x (single x v) v s
    | none => stopCount (len' x) x v 0 0 = 0 := by
  have vz : ¬ v = 0 := fun q => by subst q; simp at v0
  have al : a.length < len' x := by have := h.1.le; unfold len'; omega
  have c := stopCount_eq x e (len' x) v 0 0 a h al (by decide) (by simp; have := h.1.le; omega)
  simp only [UInt64.toNat_zero, Nat.zero_add] at c
  unfold tabsOf
  cases hr : readStops 0 (items a) with
  | none => rw [hr] at c; simpa using c
  | some s =>
    rw [hr] at c
    simp only at c
    by_cases se : s = []
    · subst se; simp only [Option.filter, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      exact UInt64.toNat_inj.1 (by simpa using c)
    have len : 0 < s.length := List.length_pos_iff.2 se
    have nz : stopCount (len' x) x v 0 0 ≠ 0 := fun q => by rw [q] at c; simp at c; omega
    simp only [Option.filter, ne_eq, se, not_false_eq_true, decide_true, if_true]
    refine ⟨nz, ?_⟩
    have good := readStops_good _ _ _ hr
    have c1 : (stopCount (len' x) x v 0 0 = 1) ↔ s.length = 1 := by rw [← UInt64.toNat_inj, c]; rfl
    by_cases q : s.length = 1
    · obtain ⟨n, rfl⟩ := List.length_eq_one_iff.1 q
      have gn := good n (by simp)
      refine .inl ⟨n, rfl, ?_, gn.1, gn.2⟩
      rw [single, if_neg (by simpa using vz), if_pos (by simpa using c1.2 q)]
      rcases item_at h with ⟨h1, _⟩ | ⟨b, r, p, j, h1, h2, h3, h4, _, h6⟩
      · rw [h1] at hr; simp [readStops] at hr
      rw [h1, readStops] at hr
      split at hr
      · rename_i good1
        rw [if_pos good1.1] at h6
        have w := itemValue_eq b (len' x) x p j 0 h6.1 good1.1 h6.1.fuel (by decide)
        simp only [UInt64.toNat_zero] at w
        rw [← h2, ← h3, w.1]
        cases ht : readStops (valueFrom 0 b) (items r) with
        | none => rw [ht] at hr; simp at hr
        | some t => rw [ht] at hr; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr; exact hr.1
      · simp at hr
    · have t0 : single x v = 0 := by
        rw [single, if_neg (by simpa using vz), if_neg (by simpa using fun z => q (c1.1 z))]
      exact .inr ⟨t0, v0, q, fun w hw => (good w hw).2, e, a, h, hr⟩
