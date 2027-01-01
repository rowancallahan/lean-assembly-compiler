-- uses: Text Opts Cells
/-- one item of LIST, "from, to": N is N-N, -M is 1-M, N- has no end (2^40, more than any line). 45 is `-` -/
def item (a : List UInt8) : Option (Nat × Nat) :=
  let p := a.takeWhile (· != 45)
  let first := if p = [] then some 1 else number p
  let last := match a.drop p.length with | [] => first | [_] => some (2 ^ 40) | _ :: q => number q
  match first, last with
  | some f, some t => if a ≠ [] ∧ a ≠ [45] ∧ 0 < f ∧ f ≤ t then some (f, t) else none
  | _, _ => none
/-- between items: a comma, a space or a tab -/
def isComma (b : UInt8) : Bool := b == 44 || b == 32 || b == 9
def items : List (List UInt8) → Option (List (Nat × Nat))
  | [] => some []
  | a :: t => match item a, items t with | some r, some l => some (r :: l) | _, _ => none
def chosen (r : List (Nat × Nat)) (k : Nat) : Bool := r.any fun r => r.1 ≤ k && k ≤ r.2
/-- the chosen ones of a list, numbered from 1 on -/
def pick {A : Type} (r : List (Nat × Nat)) (l : List A) : List A := ((l.zipIdx 1).filter fun p => chosen r p.2).map (·.1)
def cutLine (byBytes onlyWithSep : Bool) (c : UInt8) (r : List (Nat × Nat)) (l : List UInt8) : List UInt8 :=
  if byBytes then pick r l ++ [10]
  else if c ∉ l then (if onlyWithSep then [] else l ++ [10])
  else [c].intercalate (pick r (cells (· == c) [] l)) ++ [10]
/-- 98 is `b`, 99 `c`, 102 `f`, 100 `d`, 115 `s`. One of -b, -c, -f; -d and -s only with -f; -d has one character (or none: the 0 byte) -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match only (options [110, 115] [98, 99, 102, 100] [] args) with
  | none => (1, [])
  | some l =>
    let go := fun (byBytes : Bool) (c : UInt8) (w : List UInt8) => match items (cells isComma [] w) with
      | none => (1, [])
      | some r => (0, (lines inp).flatMap (cutLine byBytes (has 115 l) c r))
    match valueOf 98 l, valueOf 99 l, valueOf 102 l, valueOf 100 l with
    | some w, none, none, none => if has 115 l then (1, []) else go true 9 w
    | none, some w, none, none => if has 115 l then (1, []) else go true 9 w
    | none, none, some w, none => go false 9 w
    | none, none, some w, some [] => go false 0 w
    | none, none, some w, some [c] => go false c w
    | _, _, _, _ => (1, [])
theorem comma_eq : ∀ b : UInt8, (b.toUInt64 == 44 || b.toUInt64 == 32 || b.toUInt64 == 9) = isComma b := allBytes (by decide)
theorem itemEnd_eq (a : List UInt8) (ha : ∀ b ∈ a, ¬ isComma b) : ∀ (n : Nat) (x : List UInt8) (i j e : UInt64), Seg x i j a → (j = e ∨ j < e ∧ ∃ c, rd x j = c.toUInt64 ∧ isComma c) → a.length ≤ n → itemEnd n x i e = j := by
  induction a with
  | nil =>
    intro n x i j e h h' _; cases h.nil_eq
    cases n with
    | zero => rfl
    | succ n =>
      rcases h' with rfl | ⟨h1, c, h2, h3⟩
      · simp [itemEnd]
      · rw [itemEnd, if_neg (by rw [h2, comma_eq]; simp [h3])]
  | cons b a ih =>
    intro n x i j e h h' hn
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      have hie : i < e := by rcases h' with rfl | ⟨h4, _⟩ <;> simp only [lt64] at * <;> omega
      simp only [List.forall_mem_cons] at ha
      rw [itemEnd, if_pos (by rw [h2, comma_eq]; simp [hie, ha.1]), ih ha.2 n x _ j e h3 h' (by simpa using hn)]
theorem item_eq {x i j a} (h : Seg x i j a) : (badItem x i (sepAt (len' x) x 45 i j) j = if item a = none then 1 else 0) ∧
    ∀ r, item a = some r → (from1 x i (sepAt (len' x) x 45 i j)).toNat = r.1 ∧ (to1 x i (sepAt (len' x) x 45 i j) j).toNat = r.2 := by
  have hs := sepAt_eq 45 h
  simp only [show UInt8.toUInt64 45 = 45 from rfl] at hs
  generalize sepAt (len' x) x 45 i j = d at *
  -- from and to, as numbers; 2^41 stands for a bad one
  have key : ∃ p q : Option Nat, (from1 x i d).toNat = p.getD 2199023255552 ∧ (to1 x i d j).toNat = q.getD 2199023255552 ∧ (∀ n, p = some n → n ≤ 1099511627776) ∧ (∀ n, q = some n → n ≤ 1099511627776) ∧
      ((i == j || i == d && d + 1 == j) = true ↔ ¬ (a ≠ [] ∧ a ≠ [45])) ∧ item a = match p, q with | some f, some t => if a ≠ [] ∧ a ≠ [45] ∧ 0 < f ∧ f ≤ t then some (f, t) else none | _, _ => none := by
    rcases hs with ⟨h1, h2⟩ | ⟨p, q, rfl, h1, h2, h3, h4⟩
    · subst h2
      have hp : a.takeWhile (· != 45) = a := by
        refine takeWhile_self _ a fun b hb => ?_; simp; intro r; subst r; exact h1 hb
      have hf : (from1 x i d).toNat = (if a = [] then some 1 else number a).getD 2199023255552 := by
        rw [from1]; by_cases q : a = []
        · subst q; simp [h.nil_eq]
        · rw [if_neg (by simpa using fun r => q (h.empty_iff.1 r)), if_neg q, numIn_eq h]
      have hle : ∀ n, (if a = [] then some 1 else number a) = some n → n ≤ 1099511627776 := by
        intro n; split
        · intro r; simp at r; omega
        · exact number_le
      have hd1 : ¬ d + 1 = d := fun q => by have := h.le; have e := num_succ d (by omega); rw [q] at e; omega
      refine ⟨_, _, hf, by rw [to1, if_pos (by simp)]; exact hf, hle, hle, ?_, ?_⟩
      · have : a ≠ [45] := fun q => h1 (by simp [q])
        simp [hd1, this, h.empty_iff]
      · simp only [item, hp, List.drop_length]
    · have hp : (p ++ 45 :: q).takeWhile (· != 45) = p := by
        rw [List.takeWhile_append_of_pos (by intro b hb; simp; intro r; subst r; exact h1 hb)]; simp
      have hdr : (p ++ 45 :: q).drop p.length = 45 :: q := by simp
      have hf : (from1 x i d).toNat = (if p = [] then some 1 else number p).getD 2199023255552 := by
        rw [from1]; by_cases q : p = []
        · subst q; simp [h2.nil_eq]
        · rw [if_neg (by simpa using fun r => q (h2.empty_iff.1 r)), if_neg q, numIn_eq h2]
      have hdj : ¬ d = j := fun r => by subst r; simp [lt64] at h3
      have ht : (to1 x i d j).toNat = (match q with | [] => some (2 ^ 40) | _ :: _ => number q : Option Nat).getD 2199023255552 := by
        rw [to1, if_neg (by simpa using hdj)]
        cases q with
        | nil => rw [if_pos (by simp [h4.nil_eq])]; rfl
        | cons b q => rw [if_neg (by simpa using fun r => (by simpa using h4.empty_iff.1 r : False)), numIn_eq h4]
      refine ⟨_, _, hf, ht, ?_, ?_, ?_, ?_⟩
      · intro n; split
        · intro r; simp at r; omega
        · exact number_le
      · intro n; split
        · intro r; simp at r; omega
        · exact number_le
      · have e1 : ¬ i = j := fun r => by simpa using h.empty_iff.1 r
        simp only [beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, e1, false_or, h2.empty_iff, h4.empty_iff]
        cases p with
        | nil => simp
        | cons b p => cases p <;> simp
      · simp only [item, hp, hdr]; cases q <;> rfl
  obtain ⟨p, q, k1, k2, k3, k4, k5, k6⟩ := key
  have hbad : badItem x i d j = if (¬ (a ≠ [] ∧ a ≠ [45])) ∨ (from1 x i d).toNat = 0 ∨ 1099511627776 < (to1 x i d j).toNat ∨ (to1 x i d j).toNat < (from1 x i d).toNat then 1 else 0 := by
    have h0 : (from1 x i d = 0) ↔ (from1 x i d).toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
    rw [badItem]; congr 1; rw [← k5]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, h0, lt64, or_assoc]; rfl
  rw [hbad, k6]
  cases p with
  | none =>
    refine ⟨?_, by simp⟩
    simp at k1; rw [if_pos (by rw [k1]; cases q with
      | none => simp at k2; omega
      | some t => have := k4 t rfl; simp at k2; omega)]; simp
  | some f => cases q with
    | none => refine ⟨?_, by simp⟩; simp at k2; rw [if_pos (by omega)]; simp
    | some t =>
      have h1 := k3 f rfl; have h2 := k4 t rfl
      simp only [Option.getD_some] at k1 k2; rw [k1, k2]
      by_cases hc : a ≠ [] ∧ a ≠ [45] ∧ 0 < f ∧ f ≤ t
      · rw [if_neg (by obtain ⟨c1, c2, c3, c4⟩ := hc; simp only [ne_eq, c1, c2, not_false_eq_true, and_self, not_true_eq_false, false_or]; omega)]
        simp only [if_pos hc, reduceCtorEq, if_false, true_and]; intro r hr; cases hr; exact ⟨rfl, rfl⟩
      · rw [if_pos (by by_cases c1 : a = [] <;> by_cases c2 : a = [45] <;> simp only [ne_eq, c1, c2, not_true_eq_false, not_false_eq_true, false_and, and_false, true_and, and_self, true_or, false_or] at hc ⊢; omega)]
        simp only [if_neg hc, if_true, true_and]; intro r hr; cases hr
theorem either (p q : Bool) : (if p then 1 else if q then 1 else 0 : UInt64) = if p || q then 1 else 0 := by cases p <;> cases q <;> rfl
/-- one step of `badList` and `inList` -/
theorem step (w : List UInt8) (n : Nat) (x : List UInt8) (i e : UInt64) (h : Seg x i e w) (hn : w.length < n)
    (ih : ∀ b : List UInt8, b.length < w.length → ∀ (n : Nat) (i : UInt64), Seg x i e b → b.length < n →
      (badList n x i e == 1) = decide (items (cells isComma [] b) = none) ∧ ∀ r, items (cells isComma [] b) = some r → ∀ k, inList n x i e k = if chosen r k.toNat then 1 else 0) :
    (badList n x i e == 1) = decide (items (cells isComma [] w) = none) ∧ ∀ r, items (cells isComma [] w) = some r → ∀ k, inList n x i e k = if chosen r k.toNat then 1 else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
  -- is k in the item r?
  have one : ∀ {j a} (hj : Seg x i j a) (r : Nat × Nat), item a = some r → ∀ k : UInt64, (decide (from1 x i (sepAt (len' x) x 45 i j) ≤ k) && decide (k ≤ to1 x i (sepAt (len' x) x 45 i j) j)) = (decide (r.1 ≤ k.toNat) && decide (k.toNat ≤ r.2)) := by
    intro j a hj r hr k
    obtain ⟨k1, k2⟩ := (item_eq hj).2 r hr
    simp only [UInt64.le_iff_toNat_le, k1, k2]
  rcases cellCases isComma w with h1 | ⟨a, c, b, rfl, h1, h2⟩
  · have hj := itemEnd_eq w h1 (len' x) x i e e h (.inl rfl) h.fuel
    have hl : ¬ e < e := by simp [lt64]
    rw [badList, cells_all _ w h1]
    simp only [hj, hl, if_false, List.nil_append, (item_eq h).1, items]
    obtain ⟨o, hi⟩ : ∃ o, item w = o := ⟨_, rfl⟩
    cases o with
    | none => simp [hi]
    | some r =>
      simp only [hi]
      refine ⟨by simp, fun r' hr' k => ?_⟩
      simp only [Option.some.injEq] at hr'; subst hr'
      rw [inList]; simp only [hj, hl, if_false, one h r hi k, chosen, List.any_cons, List.any_nil, Bool.or_false]
  · obtain ⟨j, j1, j2⟩ := h.append
    obtain ⟨g1, g2, g3, _⟩ := j2.cons
    have hj := itemEnd_eq a h1 (len' x) x i j e j1 (.inr ⟨g1, c, g2, h2⟩) j1.fuel
    simp only [List.length_append, List.length_cons] at hn
    obtain ⟨i1, i2⟩ := ih b (by simp; omega) n (j + 1) g3 (by omega)
    rw [badList, cells_cut _ a c b h1 h2]
    simp only [hj, g1, if_true, List.nil_append, (item_eq j1).1, items]
    obtain ⟨o, hi⟩ : ∃ o, item a = o := ⟨_, rfl⟩
    obtain ⟨u, ht⟩ : ∃ u, items (cells isComma [] b) = u := ⟨_, rfl⟩
    cases o with
    | none => simp [hi]
    | some r =>
      cases u with
      | none => simp only [ht, hi] at i1 ⊢; simpa using i1
      | some t =>
        simp only [ht, hi] at i1 ⊢
        refine ⟨by simpa using i1, fun r' hr' k => ?_⟩
        simp only [Option.some.injEq] at hr'; subst hr'
        rw [inList]; simp only [hj, g1, if_true, one j1 r hi k, chosen, List.any_cons, i2 t ht k]
        exact either _ _
theorem list_eq (N : Nat) : ∀ (w : List UInt8), w.length ≤ N → ∀ (n : Nat) (x : List UInt8) (i e : UInt64), Seg x i e w → w.length < n →
    (badList n x i e == 1) = decide (items (cells isComma [] w) = none) ∧ ∀ r, items (cells isComma [] w) = some r → ∀ k, inList n x i e k = if chosen r k.toNat then 1 else 0 := by
  induction N with
  | zero => intro w hw n x i e h hn; exact step w n x i e h hn fun b hb => by omega
  | succ N ih => intro w hw n x i e h hn; exact step w n x i e h hn fun b hb n i h hn => ih b (by omega) n x i e h hn
theorem pick_cons {A : Type} (r : List (Nat × Nat)) (k : Nat) (a : A) (l : List A) : (((a :: l).zipIdx k).filter fun p => chosen r p.2).map (·.1) = (if chosen r k then [a] else []) ++ ((l.zipIdx (k + 1)).filter fun p => chosen r p.2).map (·.1) := by
  rw [List.zipIdx_cons, List.filter_cons]; split <;> rfl
theorem bytes_eq {x p q} (r : List (Nat × Nat)) (hr : ∀ k, inList (len' x) x p q k = if chosen r k.toNat then 1 else 0) (l : List UInt8) : ∀ (n : Nat) (i j k : UInt64) (o : List UInt8), Seg x i j l → l.length ≤ n → k.toNat + l.length < 2 ^ 34 →
    bytes n x p q i j k o = o ++ ((l.zipIdx k.toNat).filter fun p => chosen r p.2).map (·.1) := by
  induction l with
  | nil => intro n i j k o h _ _; cases n <;> simp [bytes, h.nil]
  | cons b l ih =>
    intro n i j k o h hn hk
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    simp only [List.length_cons] at hk
    cases n with
    | zero => simp at hn
    | succ n =>
      have hs := num_succ k (by omega)
      rw [bytes, if_pos g1, ih n _ j (k + 1) _ g3 (by simpa using hn) (by omega), hr, hs, pick_cons, g2, bit]
      cases chosen r k.toNat <;> simp [put]
theorem fstep {x p q} {c : UInt8} {r : List (Nat × Nat)} (hr : ∀ k, inList (len' x) x p q k = if chosen r k.toNat then 1 else 0) (l : List UInt8) (n : Nat) (i j k : UInt64) (f : Bool) (o : List UInt8) (h : Seg x i j l) (hn : l.length < n) (hk : k.toNat + l.length < 2 ^ 34)
    (ih : ∀ b : List UInt8, b.length < l.length → ∀ (n : Nat) (i k : UInt64) (f : Bool) (o : List UInt8), Seg x i j b → b.length < n → k.toNat + b.length < 2 ^ 34 →
      fields n x p q c.toUInt64 i j k (if f then 1 else 0) o = o ++ let L := (((cells (· == c) [] b).zipIdx k.toNat).filter fun p => chosen r p.2).map (·.1); if f then [c].intercalate L else L.flatMap (c :: ·)) :
    fields n x p q c.toUInt64 i j k (if f then 1 else 0) o = o ++ let L := (((cells (· == c) [] l).zipIdx k.toNat).filter fun p => chosen r p.2).map (·.1); if f then [c].intercalate L else L.flatMap (c :: ·) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
  rw [fields]
  rcases sepAt_eq c h with ⟨h1, h2⟩ | ⟨a, b, rfl, h1, h2, h3, h4⟩
  · have hl : ¬ j < j := by simp [lt64]
    rw [cells_all _ l (by intro b hb; simp; intro q; subst q; exact h1 hb)]
    simp only [h2, hl, if_false, hr, bit, copy_all h, pick_cons, List.zipIdx_nil, List.filter_nil, List.map_nil, List.append_nil, List.nil_append]
    cases chosen r k.toNat <;> cases f <;> simp [put, List.intercalate]
  · have hs := num_succ k (by omega)
    simp only [List.length_append, List.length_cons] at hn hk
    rw [cells_cut _ a c b (by intro b hb; simp; intro q; subst q; exact h1 hb) (by simp)]
    have next := fun f o => ih b (by simp; omega) n _ (k + 1) f o h4 (by omega) (by omega)
    have hf : (if chosen r k.toNat then 0 else if f then 1 else 0 : UInt64) = if !chosen r k.toNat && f then 1 else 0 := by cases chosen r k.toNat <;> cases f <;> rfl
    simp only [h3, if_true, hr, bit, copy_all h2, pick_cons, hf, next, hs, List.nil_append]
    cases chosen r k.toNat <;> cases f <;> simp [put, intercalate_cons]
theorem fields_eq {x p q} (c : UInt8) (r : List (Nat × Nat)) (hr : ∀ k, inList (len' x) x p q k = if chosen r k.toNat then 1 else 0) (N : Nat) : ∀ (l : List UInt8), l.length ≤ N → ∀ (n : Nat) (i j k : UInt64) (f : Bool) (o : List UInt8), Seg x i j l → l.length < n → k.toNat + l.length < 2 ^ 34 →
    fields n x p q c.toUInt64 i j k (if f then 1 else 0) o = o ++ let L := (((cells (· == c) [] l).zipIdx k.toNat).filter fun p => chosen r p.2).map (·.1); if f then [c].intercalate L else L.flatMap (c :: ·) := by
  induction N with
  | zero => intro l hl n i j k f o h hn hk; exact fstep hr l n i j k f o h hn hk fun b hb => by omega
  | succ N ih => intro l hl n i j k f o h hn hk; exact fstep hr l n i j k f o h hn hk fun b hb n i k f o h hn hk => ih b (by omega) n i j k f o h hn hk
theorem line_eq {x p q i j l} (b s : Bool) (c : UInt8) (r : List (Nat × Nat)) (hr : ∀ k, inList (len' x) x p q k = if chosen r k.toNat then 1 else 0) (h : Seg x i j l) (hl : l.length < len' x) (o : List UInt8) :
    line x p q c.toUInt64 (if b then 1 else 0) (if s then 1 else 0) i j o = o ++ cutLine b s c r l := by
  have hle := h.le
  rw [line, cutLine, bit, bit]
  cases b
  · have e : (sepAt (len' x) x c.toUInt64 i j == j) = decide (c ∉ l) := by
      rcases sepAt_eq c h with ⟨h1, h2⟩ | ⟨a, b, rfl, h1, h2, h3, h4⟩
      · simp [h1, h2]
      · have : ¬ sepAt (len' x) x c.toUInt64 i j = j := fun q => by rw [q, lt64] at h3; omega
        simp [this]
    have := fields_eq c r hr _ l (Nat.le_refl _) (len' x) i j 1 true o h hl (by simp; omega)
    simp only [if_true] at this
    simp only [Bool.false_eq_true, if_false, e, decide_eq_true_eq, copy_all h, this]
    by_cases hc : c ∈ l
    · simp [hc, put, pick]
    · cases s <;> simp [hc, put]
  · simp only [if_true, bytes_eq r hr l _ _ _ 1 _ h h.fuel (by simp; omega)]; simp [put, pick]
theorem go_eq {x p q} (b s : Bool) (c : UInt8) (r : List (Nat × Nat)) (hr : ∀ k, inList (len' x) x p q k = if chosen r k.toNat then 1 else 0) (l : List UInt8) : ∀ (n : Nat) (i e : UInt64) (o : List UInt8), Seg x i e l → l.length ≤ n → l.length < len' x →
    go n x p q c.toUInt64 (if b then 1 else 0) (if s then 1 else 0) i e o = o ++ (lines l).flatMap (cutLine b s c r) := by
  induction l using byLines with
  | nil => intro n i e o h _ _; cases n <;> simp [go, h.nil, lines_nil]
  | more l hl ih =>
    intro n i e o h hn hx
    cases n with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hl
    | succ n =>
      obtain ⟨a, t, h1, _, h3, h4, h5, h6⟩ := line_step h hl
      have ha : a.length ≤ l.length := by rcases h6 with ⟨h6, _⟩ | h6 <;> rw [h6] <;> simp
      rw [go, if_pos (h.pos hl)]
      simp only [line_eq b s c r hr h4 (by omega)]
      rw [ih t h3 n _ e _ h5 (by omega) (by omega), h1]; simp
/-- the part of `spec` after the options -/
def answer (inp : List UInt8) (vb vc vf vd : Option (List UInt8)) (s : Bool) : UInt8 × List UInt8 :=
    let go := fun (byBytes : Bool) (c : UInt8) (w : List UInt8) => match items (cells isComma [] w) with
      | none => (1, [])
      | some r => (0, (lines inp).flatMap (cutLine byBytes s c r))
    match vb, vc, vf, vd with
    | some w, none, none, none => if s then (1, []) else go true 9 w
    | none, some w, none, none => if s then (1, []) else go true 9 w
    | none, none, some w, none => go false 9 w
    | none, none, some w, some [] => go false 0 w
    | none, none, some w, some [c] => go false c w
    | _, _, _, _ => (1, [])
/-- the number `p` says where the value `a` is, 0 if there is none -/
def At (x : List UInt8) (p : UInt64) (a : Option (List UInt8)) : Prop := match a with
  | none => p = 0
  | some w => p ≠ 0 ∧ 0 ∉ w ∧ ∃ j, Seg x p j w ∧ rd x j = 0
theorem last_eq {x e inp} (hi : Seg x e (len x) inp) (hlen : inp.length < len' x) (p : UInt64) (w : List UInt8) (b s : Bool) (c : UInt8) (hp : At x p (some w)) :
    (if badList (len' x) x p (argEnd (len' x) x p) == 1 then put [] 1 else go (len' x) x p (argEnd (len' x) x p) c.toUInt64 (if b then 1 else 0) (if s then 1 else 0) e (len x) (put [] 0)) =
    (match items (cells isComma [] w) with | none => ((1, []) : UInt8 × List UInt8) | some r => (0, (lines inp).flatMap (cutLine b s c r))).1 ::
    (match items (cells isComma [] w) with | none => ((1, []) : UInt8 × List UInt8) | some r => (0, (lines inp).flatMap (cutLine b s c r))).2 := by
  obtain ⟨p0, w0, j, w1, w2⟩ := hp
  have hj := argEnd_eq w w0 (len' x) x p j w1 w2 w1.fuel
  rw [hj]
  have hw : w.length < len' x := by
    have l1 := w1.le
    have : 0 < p.toNat := Nat.pos_of_ne_zero fun q => p0 (UInt64.toNat_inj.1 q)
    unfold len'; omega
  obtain ⟨k1, k2⟩ := list_eq _ w (Nat.le_refl _) (len' x) x p j w1 hw
  rw [k1]
  cases hr : items (cells isComma [] w) with
  | none => rw [if_pos (by simp)]; rfl
  | some r => rw [if_neg (by simp), go_eq b s c r (k2 r hr) inp _ _ _ _ hi hi.fuel hlen]; rfl
theorem run_eq {x e inp} (hi : Seg x e (len x) inp) (hlen : inp.length < len' x) (b c f d s : UInt64) (vb vc vf vd : Option (List UInt8)) (hs : Bool) (h1 : At x b vb) (h2 : At x c vc) (h3 : At x f vf) (h4 : At x d vd) (h5 : s = 0 ↔ hs = false) :
    run x e b c f d s = (answer inp vb vc vf vd hs).1 :: (answer inp vb vc vf vd hs).2 := by
  have e5 : (if s == 0 then 0 else 1 : UInt64) = if hs then 1 else 0 := by cases hs <;> simp at h5 <;> simp [h5]
  have e6 : (s != 0) = hs := by cases hs <;> simp at h5 <;> simp [h5]
  have last := fun p w b c h => last_eq hi hlen p w b hs c h
  cases vb with
  | some w =>
    rw [run, e5, e6]; have hb := h1.1
    cases vc with
    | some w' => rw [if_pos (by simp [hb, h2.1])]; rfl
    | none =>
      have h2 : c = 0 := h2; subst h2
      cases vf with
      | some w' => rw [if_pos (by simp [hb, h3.1])]; rfl
      | none =>
        have h3 : f = 0 := h3; subst h3
        cases vd with
        | some w' => rw [if_pos (by simp [hb, h4.1])]; rfl
        | none =>
          have h4 : d = 0 := h4; subst h4
          cases hs
          · have := last b w true 9 h1
            simp only [UInt64.add_zero, bne_self_eq_false, beq_self_eq_true, Bool.and_false, Bool.false_and, Bool.or_self, Bool.false_eq_true, if_false, if_true, show (b == 0) = false by simpa using hb, Bool.or_false] at this ⊢; exact this
          · rw [if_pos (by simp [hb])]; rfl
  | none =>
    have h1 : b = 0 := h1; subst h1
    cases vc with
    | some w =>
      rw [run, e5, e6]; have hc := h2.1
      cases vf with
      | some w' => rw [if_pos (by simp [hc, h3.1])]; rfl
      | none =>
        have h3 : f = 0 := h3; subst h3
        cases vd with
        | some w' => rw [if_pos (by simp [hc, h4.1])]; rfl
        | none =>
          have h4 : d = 0 := h4; subst h4
          cases hs
          · have := last c w true 9 h2
            simp only [UInt64.add_zero, UInt64.zero_add, bne_self_eq_false, beq_self_eq_true, Bool.and_false, Bool.false_and, Bool.or_self, Bool.false_eq_true, if_false, if_true, show (c == 0) = false by simpa using hc, Bool.or_false] at this ⊢; exact this
          · rw [if_pos (by simp [hc])]; rfl
    | none =>
      have h2 : c = 0 := h2; subst h2
      cases vf with
      | none => have h3 : f = 0 := h3; subst h3; rw [run, if_pos (by simp)]; rfl
      | some w =>
        have hf := h3.1
        have fin : ∀ c0 : UInt8, (if d == 0 then 9 else rd x d) = c0.toUInt64 → (d ≠ 0 → ¬ rd x d = 0 → rd x (d + 1) = 0) → ∀ A : UInt8 × List UInt8,
            A = (match items (cells isComma [] w) with | none => ((1, []) : UInt8 × List UInt8) | some r => (0, (lines inp).flatMap (cutLine false hs c0 r))) → run x e 0 0 f d s = A.1 :: A.2 := by
          intro c0 hc0 hd A hA
          rw [run, e5, e6, hA, ← last f w false c0 h3, ← hc0]
          have hd' : (d != 0 && rd x d != 0 && rd x (d + 1) != 0) = false := by
            by_cases q : d = 0
            · simp [q]
            · by_cases q' : rd x d = 0
              · simp [q']
              · simp [hd q q']
          simp only [UInt64.add_zero, UInt64.zero_add, bne_self_eq_false, beq_self_eq_true, Bool.and_false, Bool.false_and, Bool.or_self, Bool.false_eq_true, if_false, if_true, show (f == 0) = false by simpa using hf, Bool.or_false, hd']
        match vd, h4 with
        | none, h4 => have h4 : d = 0 := h4; exact fin 9 (by simp [h4]) (fun q => absurd h4 q) _ rfl
        | some [], ⟨g0, g1, j, g2, g3⟩ => have := g2.nil_eq; subst this; exact fin 0 (by simp [g0, g3]) (fun _ q => absurd g3 q) _ rfl
        | some [c1], ⟨g0, g1, j, g2, g3⟩ => obtain ⟨_, k2, k3, _⟩ := g2.cons; exact fin c1 (by simp [g0, k2]) (fun _ _ => by rw [k3.nil_eq]; exact g3) _ rfl
        | some (c1 :: c2 :: t), ⟨g0, g1, j, g2, g3⟩ =>
          obtain ⟨_, k2, k3, _⟩ := g2.cons
          simp only [List.mem_cons, not_or] at g1
          rw [run, if_pos (by simp [g0, k2, k3.cons.2.1, zero8, Ne.symm g1.1, Ne.symm g1.2.1])]; rfl
theorem cut_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have ops := fun q => opt_eq (f := 0x736e) (w := 0x64666362) (F := [110, 115]) (W := [98, 99, 102, 100]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have op := ops 0
  have hi := stdin_at hf h
  have hb := (block_at h).1
  generalize block args fs inp = x at *
  have hlen : inp.length < len' x := by have l1 := hi.le; have l2 := hb.le; simp at l2; unfold len'; omega
  rw [m, spec]
  rcases op.start hb (by decide) with ⟨l, ho, h1⟩ | ⟨h1, h2⟩
  · rw [ho] at op ops ⊢
    have at1 : ∀ q : UInt8, q ∉ [110, 115] → At x (value x q.toUInt64) (valueOf q l) := by
      intro q hq; cases hv : valueOf q l with
      | none => exact (ops q).given.2 hv
      | some a => exact (ops q).value hv hq
    have h5 : value x 115 = 0 ↔ has 115 l = false := by
      have this : value x 115 = 0 ↔ valueOf 115 l = none := (ops 115).given
      unfold has; rw [this]; simp
    simp only [show UInt8.toUInt64 0 = 0 from rfl] at h1
    rw [if_neg (by simp [h1])]
    exact run_eq hi hlen _ _ _ _ _ _ _ _ _ _ (at1 98 (by decide)) (at1 99 (by decide)) (at1 102 (by decide)) (at1 100 (by decide)) h5
  · rw [show UInt8.toUInt64 0 = 0 from rfl] at h1
    rw [if_pos h1, h2]; rfl

/-! examples as theorems on `spec` itself: an ordinary case (-c), an edge (-f with -d), and an error, checked by the kernel -/
example : spec [[45, 99], [49, 45, 51]] [] ("hello\nworld\n".toUTF8.toList) = (0, "hel\nwor\n".toUTF8.toList) := by decide +kernel
example : spec [[45, 102], [50], [45, 100], [44]] [] ("a,b,c\nd,e,f\n".toUTF8.toList) = (0, "b\ne\n".toUTF8.toList) := by decide +kernel
example : spec [] [] ("x\n".toUTF8.toList) = (1, []) := by decide +kernel
