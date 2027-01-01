-- uses: Text Args Uu Chars Lit OptSpec Opts
/-! What is proved: uudecode gives back every input of uuencode (`uu` is proved to be its output), and for base64 what it writes
for ANY lines behind the `begin-base64` line (`unbase`). Of wrong input in the old format nothing is said. -/
/-! ### base64, by XCU uuencode: characters outside the table are ignored; `====` on a line of its own ends the data -/
def table : List UInt8 := text "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
def value (c : UInt8) : Option Nat := table.idxOf? c
def atEnd (l : List UInt8) : Bool := (text "====").isPrefixOf l && (l.length == 4 || l[4]? == some 10)
/-- the bytes; `a`: the `k` bits that are not written yet; `s`: at the start of a line. `=` (61) ends a group. Nothing: no `====` -/
def unbase : List UInt8 → Nat → Nat → Bool → Option (List UInt8)
  | [], _, _, _ => none
  | c :: l, a, k, s =>
    if s && atEnd (c :: l) then some [] else if c = 10 then unbase l a k true else if c = 61 then unbase l 0 0 false else
    match value c with
    | none => unbase l a k false
    | some v => if k = 0 then unbase l v 6 false else (unbase l ((a * 64 + v) % 2 ^ (k - 2)) (k - 2) false).map (((a * 64 + v) / 2 ^ (k - 2)).toUInt8 :: ·)
#guard unbase (text "YW Jj*\n\nZA==\n====\n") 0 0 true == some (text "abcd")
#guard unbase (text "YWJjY\nWJj\n====\n") 0 0 true == some (text "abcabc")
#guard unbase (text "YWJj\n") 0 0 true == none
theorem six_back : ∀ k : Fin 64, sixOf (sixChar false k.val).toUInt64 = UInt64.ofNat k.val ∧ sixChar false k.val ≠ 10 := by decide
theorem six_nat (k : Nat) (h : k < 64) : (sixOf (sixChar false k).toUInt64).toNat = k ∧ sixChar false k ≠ 10 := by
  obtain ⟨h1, h2⟩ := six_back ⟨k, h⟩; refine ⟨?_, h2⟩; simp only at h1; rw [h1]; simp; omega
theorem table_back : ∀ k : Fin 64, value (sixChar true k.val) = some k.val ∧ sixChar true k.val ≠ 10 ∧ sixChar true k.val ≠ 61 := by decide
theorem quad {x i j p q r s t} (h : Seg x i j (p :: q :: r :: s :: t)) : rd x i = p.toUInt64 ∧ rd x (i + 1) = q.toUInt64 ∧ rd x (i + 2) = r.toUInt64 ∧ rd x (i + 3) = s.toUInt64 ∧ Seg x (i + 4) j t := by
  have e2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
  have e3 : i + 2 + 1 = i + 3 := by rw [UInt64.add_assoc]; rfl
  have e4 : i + 3 + 1 = i + 4 := by rw [UInt64.add_assoc]; rfl
  obtain ⟨_, a1, h, _⟩ := h.cons; obtain ⟨_, a2, h, _⟩ := h.cons; rw [e2] at h; obtain ⟨_, a3, h, _⟩ := h.cons; rw [e3] at h; obtain ⟨_, a4, h, _⟩ := h.cons; rw [e4] at h
  exact ⟨a1, a2, a3, a4, h⟩
/-- the three bytes come back from their four numbers -/
theorem bytes_back (a b c : UInt8) (n1 n2 n3 n4 : UInt64) (h1 : n1.toNat = (a.toNat * 65536 + b.toNat * 256 + c.toNat) / 262144) (h2 : n2.toNat = (a.toNat * 65536 + b.toNat * 256 + c.toNat) / 4096 % 64)
    (h3 : n3.toNat = (a.toNat * 65536 + b.toNat * 256 + c.toNat) / 64 % 64) (h4 : n4.toNat = (a.toNat * 65536 + b.toNat * 256 + c.toNat) % 64) :
    (n1 * 4 + n2 / 16).toUInt8 = a ∧ (n2 % 16 * 16 + n3 / 4).toUInt8 = b ∧ (n3 % 4 * 64 + n4).toUInt8 = c := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
  refine ⟨?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1 <;> simp only [UInt64.toNat_toUInt8, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, h1, h2, h3, h4] <;> omega
theorem groups_back (n : Nat) : ∀ (x : List UInt8) (i j k : UInt64) (l o : List UInt8), Seg x i j (fours false l) → k.toNat = l.length → l.length ≤ n → groups n x i k o = o ++ l := by
  induction n with
  | zero => intro x i j k l o _ _ hn; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; simp [groups]
  | succ n ih =>
    intro x i j k l o h hk hn
    have num : ∀ c : UInt64, c.toNat = l.length → k = c := fun c hc => UInt64.toNat_inj.1 (by omega)
    match l, h, hk, hn, num with
    | [], _, _, _, num => rw [num 0 rfl]; simp [groups]
    | [a], h, _, _, num =>
      have ha := a.toNat_lt
      obtain ⟨r, s, hr⟩ : ∃ r s, fours false [a] = [sixChar false ((a.toNat * 65536 + (0 : UInt8).toNat * 256 + (0 : UInt8).toNat) / 262144), sixChar false ((a.toNat * 65536 + (0 : UInt8).toNat * 256 + (0 : UInt8).toNat) / 4096 % 64), r, s] := by exact ⟨_, _, rfl⟩
      obtain ⟨g1, g2, _, _, _⟩ := quad (h.of_eq hr)
      obtain ⟨b1, _⟩ := bytes_back a 0 0 _ _ (UInt64.ofNat ((a.toNat * 65536 + (0 : UInt8).toNat * 256 + (0 : UInt8).toNat) / 64 % 64)) (UInt64.ofNat ((a.toNat * 65536 + (0 : UInt8).toNat * 256 + (0 : UInt8).toNat) % 64))
        (six_nat _ (by simp; omega)).1 (six_nat _ (by omega)).1 (by simp; omega) (by simp; omega)
      rw [num 1 rfl, groups, if_neg (by decide)]; simp only [g1, g2, beq_self_eq_true, if_true, put, b1]
    | [a, b], h, _, _, num =>
      have ha := a.toNat_lt; have hb := b.toNat_lt
      obtain ⟨s, hr⟩ : ∃ s, fours false [a, b] = [sixChar false ((a.toNat * 65536 + b.toNat * 256 + (0 : UInt8).toNat) / 262144), sixChar false ((a.toNat * 65536 + b.toNat * 256 + (0 : UInt8).toNat) / 4096 % 64), sixChar false ((a.toNat * 65536 + b.toNat * 256 + (0 : UInt8).toNat) / 64 % 64), s] := by exact ⟨_, rfl⟩
      obtain ⟨g1, g2, g3, _, _⟩ := quad (h.of_eq hr)
      obtain ⟨b1, b2, _⟩ := bytes_back a b 0 _ _ _ (UInt64.ofNat ((a.toNat * 65536 + b.toNat * 256 + (0 : UInt8).toNat) % 64))
        (six_nat _ (by simp; omega)).1 (six_nat _ (by omega)).1 (six_nat _ (by omega)).1 (by simp; omega)
      rw [num 2 rfl, groups, if_neg (by decide)]; simp only [g1, g2, g3, show ((2 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false, beq_self_eq_true, if_true, put, b1, b2]; simp
    | a :: b :: c :: l, h, hk, hn, num =>
      have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
      obtain ⟨g1, g2, g3, g4, g5⟩ := quad (t := fours false l) (h.of_eq rfl)
      obtain ⟨b1, b2, b3⟩ := bytes_back a b c _ _ _ _ (six_nat _ (by omega)).1 (six_nat _ (by omega)).1 (six_nat _ (by omega)).1 (six_nat _ (by omega)).1
      simp only [List.length_cons] at hk hn
      have ne : ∀ c : UInt64, c.toNat < 3 → (k == c) = false := fun c hc => by simp; intro q; rw [q] at hk; omega
      rw [groups]; simp only [ne 0 (by decide), ne 1 (by decide), ne 2 (by decide), Bool.false_eq_true, if_false, g1, g2, g3, g4, put, b1, b2, b3]
      rw [ih x _ j _ l _ g5 (by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega), hk]; simp) (by omega)]; simp
theorem fours_len (m : Bool) : ∀ l, (fours m l).length = (l.length + 2) / 3 * 4
  | [] => rfl
  | [a] => by cases m <;> simp [fours, four]
  | [a, b] => by cases m <;> simp [fours, four]
  | a :: b :: c :: l => by rw [fours, List.length_append, fours_len m l]; simp [four]; omega
theorem four_mem (a b c d : UInt8) (h : d ∈ four false a b c) : d ≠ 10 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
  simp only [four, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact (six_nat _ (by omega)).2
theorem fours_10 : ∀ l, 10 ∉ fours false l
  | [] => by simp [fours]
  | [a] => fun h => four_mem _ _ _ _ h rfl
  | [a, b] => fun h => four_mem _ _ _ _ h rfl
  | a :: b :: c :: l => fun h => by
    rw [fours, List.mem_append] at h; rcases h with h | h
    · exact four_mem _ _ _ _ h rfl
    · exact fours_10 l h
/-- a line whose text is known -/
theorem line_known {x i e a b} (h : Seg x i e (a ++ 10 :: b)) (ha : 10 ∉ a) : ∃ j, lineEnd (len' x) x i e = j ∧ Seg x i j a ∧ Seg x (nextLine j e) e b := by
  obtain ⟨j, h1, h2⟩ := h.append
  obtain ⟨g1, g2, g3, _⟩ := h2.cons
  refine ⟨j, lineEnd_eq a ha _ x i j e h1 (.inr ⟨g1, g2⟩) ?_, h1, ?_⟩
  · have := h1.le; have := h2.le; simp at this; unfold len'; omega
  · rw [nextLine, if_pos g1]; exact g3
theorem go_back (N : Nat) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (l o g : List UInt8), l.length ≤ N → (coded false N l).length < n → Seg x i e (coded false N l ++ ([96] ++ 10 :: g)) →
    go n x i e o = o ++ l := by
  have stop : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (o g : List UInt8), 0 < n → Seg x i e ([96] ++ 10 :: g) → go n x i e o = o := by
    intro n x i e o g hn h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [go, if_neg (by simp [h.pos (by simp)])]
    have : rd x i = 96 := h.cons.2.1
    simp [this, sixOf, show ((96 : UInt64) - 32) &&& 63 = 0 from rfl, show (64 : UInt64) &&& 63 = 0 from rfl]
  induction N with
  | zero => intro n x i e l o g hl hn h; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rw [stop n x i e o g (by omega) h]; simp
  | succ N ih =>
    intro n x i e l o g hl hn h
    by_cases l0 : l = []
    · subst l0; rw [stop n x i e o g (by omega) (h.of_eq rfl)]; simp
    · have lp := List.length_pos_iff.2 l0
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      rw [coded, if_neg l0] at h hn
      generalize hc : l.take 45 = c at *
      have cl : c.length ≤ 45 ∧ 0 < c.length := by rw [← hc]; simp; omega
      have c0 : c ≠ [] := List.length_pos_iff.1 cl.2
      have hd := List.take_append_drop 45 l; rw [hc] at hd
      have fl := fours_len false c
      have rest := fun n x i o hn h => ih n x i e (l.drop 45) o g (by simp; omega) hn h
      obtain ⟨j, e1, e2, e3⟩ := line_known (a := (c.length + 32).toUInt8 :: fours false c) (b := coded false N (l.drop 45) ++ ([96] ++ 10 :: g)) (h.of_eq (by simp)) (by
        simp only [List.mem_cons, not_or]; refine ⟨fun q => ?_, fours_10 _⟩
        have := congrArg UInt8.toNat q; simp [Nat.toUInt8] at this; omega)
      obtain ⟨g1, g2, g3, _⟩ := e2.cons
      have kn : (sixOf (c.length + 32).toUInt8.toUInt64).toNat = c.length := by
        have : (c.length + 32).toUInt8.toUInt64 = UInt64.ofNat (c.length + 32) := UInt64.toNat_inj.1 (by simp [Nat.toUInt8]; omega)
        rw [this]; have : ∀ k : Fin 46, (sixOf (UInt64.ofNat (k.val + 32))).toNat = k.val := by decide
        exact this ⟨c.length, by omega⟩
      rw [go, if_neg (by simp [h.pos (by simp)])]
      simp only [e1, g2]
      generalize sixOf (c.length + 32).toUInt8.toUInt64 = k at *
      have k0 : ¬ (k == 0) = true := by simp; intro q; rw [q] at kn; simp at kn; omega
      have sz : ¬ j - (i + 1) < (k + 2) / 3 * 4 := by
        rw [lt64, g3.size, fl, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_add, kn]; simp only [UInt64.reduceToNat]; omega
      rw [if_neg k0, if_neg sz]
      have gb := groups_back (len' x) x (i + 1) j k c o g3 kn (by have := g3.fuel; omega)
      rw [gb, rest n x _ _ (by simp at hn; omega) e3, List.append_assoc, hd]
/-! ### base64 -/
theorem table_byte : ∀ c : UInt8, ((inTable c.toUInt64 == 0) = (value c).isNone) ∧ (sixOf64 c.toUInt64).toNat = (value c).getD (sixOf64 c.toUInt64).toNat ∧ (value c).getD 0 < 64 := allBytes (by decide)
theorem lit4 {x i j c d e f r} (h : Seg x i j (c :: d :: e :: f :: r)) : (lit 8 x i 0x3d3d3d3d == 1) = decide (c = 61 ∧ d = 61 ∧ e = 61 ∧ f = 61) := by
  obtain ⟨h1, h2, h3, h4, _⟩ := quad h
  have e2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
  have e3 : i + 2 + 1 = i + 3 := by rw [UInt64.add_assoc]; rfl
  have q : ∀ c : UInt8, (c.toUInt64 == 61) = decide (c = 61) := fun c => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, eqn _ _ (by decide)]; rfl
  have a1 : (0x3d3d3d3d : UInt64) &&& 255 = 61 := by decide
  have a2 : (0x3d3d3d : UInt64) &&& 255 = 61 := by decide
  have a3 : (0x3d3d : UInt64) &&& 255 = 61 := by decide
  have a4 : (0x3d : UInt64) &&& 255 = 61 := by decide
  have b1 : (0x3d3d3d3d : UInt64) >>> 8 = 0x3d3d3d := by decide
  have b2 : (0x3d3d3d : UInt64) >>> 8 = 0x3d3d := by decide
  have b3 : (0x3d3d : UInt64) >>> 8 = 0x3d := by decide
  have b4 : (0x3d : UInt64) >>> 8 = 0 := by decide
  have z1 : ((0x3d3d3d3d : UInt64) == 0) = false := by decide
  have z2 : ((0x3d3d3d : UInt64) == 0) = false := by decide
  have z3 : ((0x3d3d : UInt64) == 0) = false := by decide
  have z4 : ((0x3d : UInt64) == 0) = false := by decide
  simp only [lit, z1, z2, z3, z4, a1, a2, a3, a4, b1, b2, b3, b4, h1, h2, h3, h4, e2, e3, q, beq_self_eq_true, Bool.false_eq_true, if_false, if_true, decide_eq_true_eq]
  by_cases p1 : c = 61 <;> by_cases p2 : d = 61 <;> by_cases p3 : e = 61 <;> by_cases p4 : f = 61 <;> simp [p1, p2, p3, p4]
/-- the program's test for the end is `atEnd` -/
theorem end_eq {x i l} (h : Seg x i (len x) l) : (decide (i + 3 < len x) && lit 8 x i 0x3d3d3d3d == 1 && (i + 4 == len x || rd x (i + 4) == 10)) = atEnd l := by
  have le := h.le
  have t3 : (i + 3).toNat = i.toNat + 3 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have lt : (i + 3 < len x) ↔ 3 < l.length := by rw [lt64, t3]; omega
  by_cases n : ¬ 3 < l.length
  · have : atEnd l = false := by
      rw [atEnd, Bool.and_eq_false_iff]; left
      rw [Bool.eq_false_iff]; intro p
      have := (List.isPrefixOf_iff_prefix.1 p).length_le
      have t : (text "====").length = 4 := by decide
      omega
    rw [this, decide_eq_false (fun q => n (lt.1 q))]; rfl
  · replace n : 3 < l.length := Classical.not_not.1 n
    match l, h, n with
    | c :: d :: e :: f :: r, h, _ =>
      obtain ⟨_, _, _, _, g⟩ := quad h
      rw [decide_eq_true (lt.2 (by simp)), Bool.true_and, lit4 h, atEnd]
      have pre : (text "====").isPrefixOf (c :: d :: e :: f :: r) = decide (c = 61 ∧ d = 61 ∧ e = 61 ∧ f = 61) := by
        have t : text "====" = [61, 61, 61, 61] := by decide
        rw [t, Bool.eq_iff_iff, decide_eq_true_eq]
        simp only [List.isPrefixOf, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
        constructor <;> rintro ⟨rfl, rfl, rfl, rfl⟩ <;> decide
      rw [pre]
      congr 1
      cases r with
      | nil => have : i + 4 = len x := g.nil_eq
               simp [this]
      | cons y r =>
        obtain ⟨g1, g2, _, _⟩ := g.cons
        have ne : (i + 4 == len x) = false := by
          rw [beq_eq_false_iff_ne]; intro q; rw [q, lt64] at g1; omega
        have y10 : (y.toUInt64 == 10) = (y == 10) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eqn _ _ (by decide)]; rfl
        rw [ne, g2, y10, Bool.false_or]
        simp
theorem stream_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i A K : UInt64) (a k : Nat) (s : Bool) (o : List UInt8), Seg x i (len x) l → l.length < n → A.toNat = a → K.toNat = k → a < 2 ^ k →
    k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 → stream n x i (len x) A K (if s then 1 else 0) o = (match unbase l a k s with | some r => o ++ r | none => put [] 1) := by
  induction l with
  | nil =>
    intro n x i A K a k s o h hn _ _ _ _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [stream, if_pos (by simp [h.nil])]; rfl
  | cons c l ih =>
    intro n x i A K a k s o h hn hA hK ha hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    have hn' : l.length < n := by simpa using hn
    have a64 : a < 64 := by rcases hk with h | h | h | h <;> subst h <;> simp only [Nat.reducePow] at ha <;> omega
    have next : ∀ (A K : UInt64) (a k : Nat) (s : Bool) (o : List UInt8), A.toNat = a → K.toNat = k → a < 2 ^ k → k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 →
        stream n x (i + 1) (len x) A K (if s then 1 else 0) o = (match unbase l a k s with | some r => o ++ r | none => put [] 1) :=
      fun A K a k s o => ih n x (i + 1) A K a k s o g3 hn'
    have cond : (((if s then 1 else 0 : UInt64) == 1) && decide (i + 3 < len x) && lit 8 x i 0x3d3d3d3d == 1 && (i + 4 == len x || rd x (i + 4) == 10)) = (s && atEnd (c :: l)) := by
      have e := end_eq h
      have f : ((0 : UInt64) == 1) = false := rfl
      cases s <;> simp only [Bool.false_eq_true, if_false, if_true, f, Bool.false_and, Bool.true_and, beq_self_eq_true]
      exact e
    have eq10 : (c.toUInt64 == 10) = decide (c = 10) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, eqn _ _ (by decide)]; rfl
    have eq61 : (c.toUInt64 == 61) = decide (c = 61) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, eqn _ _ (by decide)]; rfl
    rw [stream, if_neg (by simp [g1]), unbase]
    simp only [g2, cond, eq10, eq61, decide_eq_true_eq]
    by_cases p0 : (s && atEnd (c :: l)) = true
    · simp only [if_pos p0, List.append_nil]
    simp only [if_neg p0]
    by_cases p1 : c = 10
    · simp only [if_pos p1]; exact next A K a k true o hA hK ha hk
    simp only [if_neg p1]
    by_cases p2 : c = 61
    · simp only [if_pos p2]; exact next 0 0 0 0 false o rfl rfl (by decide) (.inl rfl)
    simp only [if_neg p2]
    obtain ⟨t1, t2, t3⟩ := table_byte c
    cases v : value c with
    | none =>
      rw [v] at t1; have t1 : (inTable c.toUInt64 == 0) = true := t1
      simp only [if_pos t1]; exact next A K a k false o hA hK ha hk
    | some w =>
      rw [v] at t1 t2 t3; simp only [Option.isNone_some, Option.getD_some] at t1 t2 t3
      simp only [t1, Bool.false_eq_true, if_false]
      have vn : (A * 64 + sixOf64 c.toUInt64).toNat = a * 64 + w := by
        rw [UInt64.toNat_add, UInt64.toNat_mul, t2, hA]; simp only [UInt64.reduceToNat]; omega
      have k0 : (K == 0) = decide (k = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, hK]; rfl
      simp only [k0, decide_eq_true_eq]
      by_cases z : k = 0
      · have a0 : a = 0 := by rw [z] at ha; omega
        simp only [if_pos z]; exact next _ 6 w 6 false o (by rw [vn, a0]; omega) rfl t3 (.inr (.inr (.inr rfl)))
      simp only [if_neg z]
      have step : ∀ (r mask : UInt64) (rn : Nat), r.toNat = rn → rn = 0 ∨ rn = 2 ∨ rn = 4 → mask.toNat = 2 ^ rn - 1 → k - 2 = rn →
          stream n x (i + 1) (len x) ((A * 64 + sixOf64 c.toUInt64) &&& mask) r 0 (put o ((A * 64 + sixOf64 c.toUInt64) >>> r)) =
          (match (unbase l ((a * 64 + w) % 2 ^ (k - 2)) (k - 2) false).map (((a * 64 + w) / 2 ^ (k - 2)).toUInt8 :: ·) with | some r => o ++ r | none => put [] 1) := by
        intro r mask rn hr hrn hm hk2
        have low : ((A * 64 + sixOf64 c.toUInt64) &&& mask).toNat = (a * 64 + w) % 2 ^ rn := by
          rw [UInt64.toNat_and, vn, hm, Nat.and_two_pow_sub_one_eq_mod]
        have high : ((A * 64 + sixOf64 c.toUInt64) >>> r).toUInt8 = ((a * 64 + w) / 2 ^ rn).toUInt8 := by
          apply UInt8.toNat_inj.1
          rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, vn, hr, Nat.shiftRight_eq_div_pow, show rn % 64 = rn by omega]; simp
        rw [hk2]
        have := next _ r _ rn false (put o ((A * 64 + sixOf64 c.toUInt64) >>> r)) low hr (Nat.mod_lt _ (Nat.pow_pos (by omega))) (by omega)
        rw [show (if false = true then 1 else 0 : UInt64) = 0 from rfl] at this
        rw [this, put_eq, high]
        cases unbase l ((a * 64 + w) % 2 ^ rn) rn false <;> simp
      have K2 : ∀ m : UInt64, m.toNat = k → K = m := fun m hm => UInt64.toNat_inj.1 (by omega)
      rcases hk with h | h | h | h
      · exact absurd h z
      · rw [K2 2 (by simp [h])]; exact step _ _ 0 rfl (.inl rfl) rfl (by omega)
      · rw [K2 4 (by simp [h])]; exact step _ _ 2 rfl (.inr (.inl rfl)) rfl (by omega)
      · rw [K2 6 (by simp [h])]; exact step _ _ 4 rfl (.inr (.inr rfl)) rfl (by omega)
/-! ### base64 of `uuencode` comes back -/
theorem toU8 (u : UInt8) : u.toNat.toUInt8 = u := UInt8.ofNat_toNat
/-- one character of the table -/
theorem take1 (c : Nat) (hc : c < 64) (l : List UInt8) (a k : Nat) (s : Bool) : unbase (sixChar true c :: l) a k s =
    if k = 0 then unbase l c 6 false else (unbase l ((a * 64 + c) % 2 ^ (k - 2)) (k - 2) false).map (((a * 64 + c) / 2 ^ (k - 2)).toUInt8 :: ·) := by
  obtain ⟨h1, h2, h3⟩ := table_back ⟨c, hc⟩
  simp only at h1 h2 h3
  have e : atEnd (sixChar true c :: l) = false := by
    have t : text "====" = [61, 61, 61, 61] := by decide
    rw [atEnd, t]; simp [List.isPrefixOf, Ne.symm h3]
  rw [unbase, e, Bool.and_false, if_neg (by decide), if_neg h2, if_neg h3, h1]
theorem pad (l : List UInt8) (a k : Nat) : unbase (61 :: l) a k false = unbase l 0 0 false := by
  rw [unbase, Bool.false_and, if_neg (by decide), if_neg (by decide), if_pos rfl]
theorem newline (l : List UInt8) (a k : Nat) (s : Bool) : unbase (10 :: l) a k s = unbase l a k true := by
  have e : atEnd (10 :: l) = false := by
    have t : text "====" = [61, 61, 61, 61] := by decide
    rw [atEnd, t]; simp [List.isPrefixOf]
  rw [unbase, e, Bool.and_false, if_neg (by decide), if_pos rfl]
theorem line_back (rest : List UInt8) : ∀ (l : List UInt8) (s : Bool), unbase (fours true l ++ 10 :: rest) 0 0 s = (unbase rest 0 0 true).map (l ++ ·)
  | [], s => by simp [fours, newline]
  | [a], s => by
    have ha := a.toNat_lt
    rw [fours, if_pos rfl]
    simp only [four, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    rw [take1 _ (by simp; omega), if_pos rfl, take1 _ (by omega), if_neg (by omega), pad, pad, newline]
    have e : ((a.toNat * 65536 + (0 : UInt8).toNat * 256 + (0 : UInt8).toNat) / 262144 * 64 + (a.toNat * 65536 + (0 : UInt8).toNat * 256 + (0 : UInt8).toNat) / 4096 % 64) / 2 ^ (6 - 2) = a.toNat := by simp; omega
    rw [e, toU8]
    try (cases unbase rest 0 0 true <;> simp)
  | [a, b], s => by
    have ha := a.toNat_lt; have hb := b.toNat_lt
    rw [fours, if_pos rfl]
    simp only [four, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    rw [take1 _ (by simp; omega), if_pos rfl, take1 _ (by omega), if_neg (by omega), take1 _ (by omega), if_neg (by omega), pad, newline]
    generalize hn : a.toNat * 65536 + b.toNat * 256 + (0 : UInt8).toNat = n
    simp only [UInt8.toNat_zero, Nat.add_zero] at hn
    have e1 : (n / 262144 * 64 + n / 4096 % 64) / 2 ^ (6 - 2) = a.toNat := by simp; omega
    have e2 : ((n / 262144 * 64 + n / 4096 % 64) % 2 ^ (6 - 2) * 64 + n / 64 % 64) / 2 ^ (6 - 2 - 2) = b.toNat := by simp; omega
    rw [e1, e2, toU8, toU8]
    cases unbase rest 0 0 true <;> simp
  | a :: b :: c :: l, s => by
    have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
    rw [fours]
    simp only [four, List.cons_append, List.nil_append]
    rw [take1 _ (by omega), if_pos rfl, take1 _ (by omega), if_neg (by omega), take1 _ (by omega), if_neg (by omega), take1 _ (by omega), if_neg (by omega)]
    generalize hn : a.toNat * 65536 + b.toNat * 256 + c.toNat = n
    have e1 : (n / 262144 * 64 + n / 4096 % 64) / 2 ^ (6 - 2) = a.toNat := by simp; omega
    have e2 : ((n / 262144 * 64 + n / 4096 % 64) % 2 ^ (6 - 2) * 64 + n / 64 % 64) / 2 ^ (6 - 2 - 2) = b.toNat := by simp; omega
    have e3 : (((n / 262144 * 64 + n / 4096 % 64) % 2 ^ (6 - 2) * 64 + n / 64 % 64) % 2 ^ (6 - 2 - 2) * 64 + n % 64) / 2 ^ (6 - 2 - 2 - 2) = c.toNat := by simp; omega
    have e4 : (((n / 262144 * 64 + n / 4096 % 64) % 2 ^ (6 - 2) * 64 + n / 64 % 64) % 2 ^ (6 - 2 - 2) * 64 + n % 64) % 2 ^ (6 - 2 - 2 - 2) = 0 := by simp [Nat.mod_one]
    rw [e1, e2, e3, e4, show 6 - 2 - 2 - 2 = 0 from rfl, line_back rest l, toU8, toU8, toU8]
    cases unbase rest 0 0 true <;> simp
theorem coded_back (N : Nat) : ∀ l : List UInt8, l.length ≤ N → unbase (coded true N l ++ [61, 61, 61, 61, 10]) 0 0 true = some l := by
  have stop : unbase [61, 61, 61, 61, 10] 0 0 true = some [] := by
    have e : atEnd [61, 61, 61, 61, 10] = true := by decide
    rw [unbase, e]; rfl
  induction N with
  | zero => intro l hl; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; exact stop
  | succ N ih =>
    intro l hl
    by_cases l0 : l = []
    · subst l0; simpa [coded] using stop
    have lp := List.length_pos_iff.2 l0
    rw [coded, if_neg l0]
    simp only [if_true, List.nil_append, List.append_assoc, List.singleton_append, List.cons_append]
    rw [line_back, ih (l.drop 45) (by simp; omega)]
    simp [List.take_append_drop]
/-- `lit` on a text that is long enough -/
theorem lit_long (n : Nat) : ∀ (x : List UInt8) (i j s : UInt64) (l : List UInt8), Seg x i j l → n ≤ l.length → lit n x i s = if (unpack n s).isPrefixOf l then 1 else 0 := by
  induction n with
  | zero => intro x i j s l _ _; simp [lit, unpack]
  | succ n ih =>
    intro x i j s l h hn
    cases l with
    | nil => simp at hn
    | cons b l =>
      obtain ⟨g1, g2, g3, _⟩ := h.cons
      have hc : (s &&& 255) = (s &&& 255).toUInt8.toUInt64 := UInt64.toNat_inj.1 (by
        have := Nat.and_two_pow_sub_one_eq_mod s.toNat 8
        simp only [UInt64.toNat_and, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]; simp at this ⊢; omega)
      rw [lit, unpack]
      by_cases q : s = 0
      · simp [q]
      · simp only [beq_iff_eq, if_neg q, g2]
        have e : (b.toUInt64 = s &&& 255) = (b = (s &&& 255).toUInt8) := (congrArg (b.toUInt64 = ·) hc).trans (u8c _ _)
        simp only [e, ih x _ j _ l g3 (by simpa using hn)]
        by_cases r : b = (s &&& 255).toUInt8
        · rw [if_pos r, List.isPrefixOf, r]; simp
        · have r' : ((s &&& 255).toUInt8 == b) = false := by rw [Bool.eq_false_iff]; simpa using Ne.symm r
          rw [if_neg r, List.isPrefixOf, r']; rfl
/-- `-` or `/dev/stdout`: the two names for standard output -/
def toStdout (v : List UInt8) : Prop := v = text "-" ∨ v = text "/dev/stdout"
theorem isStdout_eq {x p j a} (h : Seg x p j a) (h0 : 0 ∉ a) (hz : rd x j = 0) : isStdout x p = 1 ↔ a = text "-" ∨ a = text "/dev/stdout" := by
  have dash : (rd x p == 45 && rd x (p + 1) == 0) = true ↔ a = text "-" := by
    cases a with
    | nil => cases h.nil_eq; simp [hz, text]
    | cons c r =>
      obtain ⟨_, g1, g2, _⟩ := h.cons
      have c0 : c ≠ 0 := fun q => h0 (by simp [q])
      have e45 : (c.toUInt64 = 45) = (c = 45) := propext ⟨fun h => UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat h), fun h => by rw [h]; rfl⟩
      cases r with
      | nil => rw [g1, show p + 1 = j from g2.nil_eq, hz]; simp [e45, text]
      | cons d r =>
        obtain ⟨_, k1, _, _⟩ := g2.cons
        have d0 : d ≠ 0 := fun q => h0 (by simp [q])
        rw [g1, k1]; simp [e45, zero8, d0, text]
  have dev : (lit 4 x p 0x7665642f == 1 && isArg 8 x (p + 4) 0x74756f6474732f == 1) = true ↔ a = text "/dev/stdout" := by
    have u : unpack 4 0x7665642f = text "/dev" := by decide
    rw [lit_eq 4 x p j _ a h0 (by rw [u]; decide) h hz, u]
    by_cases q : (text "/dev").isPrefixOf a = true
    · obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 q
      obtain ⟨m, m1, m2⟩ := Seg.append h
      have e4 : p + 4 = m := UInt64.toNat_inj.1 (by
        have l1 := m1.size; have := m1.le; have := m2.le; have := h.size
        have n4 : (text "/dev").length = 4 := by decide
        rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega)
      have r0 : 0 ∉ r := fun w => h0 (List.mem_append_right _ w)
      rw [if_pos q, e4, word_eq _ (text "/stdout") (by decide) r0 m2 hz]
      have split : text "/dev/stdout" = text "/dev" ++ text "/stdout" := by decide
      rw [split]; simp [List.append_cancel_left_eq]
    · rw [if_neg q]
      simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_and, Bool.false_eq_true, false_iff]
      intro w; exact q (by rw [w]; decide)
  unfold isStdout
  by_cases c : (rd x p == 45 && rd x (p + 1) == 0) = true
  · rw [if_pos c]; exact ⟨fun _ => .inl (dash.1 c), fun _ => rfl⟩
  rw [if_neg c]
  by_cases d : (lit 4 x p 0x7665642f == 1 && isArg 8 x (p + 4) 0x74756f6474732f == 1) = true
  · rw [if_pos d]; exact ⟨fun _ => .inr (dev.1 d), fun _ => rfl⟩
  rw [if_neg d]
  refine ⟨fun w => absurd w (by decide), fun w => ?_⟩
  rcases w with w | w
  · exact absurd (dash.2 w) c
  · exact absurd (dev.2 w) d
/-- behind a `begin-base64` line, whatever follows -/
theorem start_base64 (name body : List UInt8) (hn : 10 ∉ name) {x : List UInt8} {a : UInt64} (hs : x.length < 2 ^ 32) (h : Seg x a (len x) (text "begin-base64 644 " ++ name ++ [10] ++ body)) :
    start (len' x) x a (len x) = (match unbase body 0 0 true with | some r => 0 :: r | none => [1]) := by
  obtain ⟨n, hnx⟩ : ∃ n, len' x = n + 1 := by
    have := h.le; have := h.2.1; have : 0 < (text "begin-base64 644 " ++ name ++ [10] ++ body).length := by simp only [List.length_append, List.length_cons, List.length_nil]; omega
    exact ⟨len' x - 1, by unfold len'; omega⟩
  have hle := h.le
  have st : start (len' x) x a (len x) = start (n + 1) x a (len x) := by rw [hnx]
  have hne : text "begin-base64 644 " ++ name ++ [10] ++ body ≠ [] := by simp
  rw [st, start, if_neg (by simp [h.pos hne])]
  obtain ⟨j, e1, e2, e3⟩ := line_known (a := text "begin-base64 644 " ++ name) (b := body) (h.of_eq (by simp)) (by simp [text, hn])
  have big : a + 13 < len x := by rw [lt64]; simp [text] at hle ⊢; omega
  obtain ⟨p, q1, q2⟩ := Seg.append (a := text "begin-ba") (b := text "se64 644 " ++ name) (e2.of_eq (by simp [text]))
  have hp : a + 8 = p := UInt64.toNat_inj.1 (by have := q1.le; simp [text] at this ⊢; omega)
  rw [← hp] at q2
  have l1 := lit_long 8 x a j 0x61622d6e69676562 _ e2 (by simp [text])
  have l2 := lit_long 8 x (a + 8) j 0x2034366573 _ q2 (by simp [text])
  rw [if_pos (show (unpack 8 0x61622d6e69676562).isPrefixOf (text "begin-base64 644 " ++ name) = true from rfl)] at l1
  rw [if_pos (show (unpack 8 0x2034366573).isPrefixOf (text "se64 644 " ++ name) = true from rfl)] at l2
  simp only [e1, l1, l2, big, decide_true, beq_self_eq_true, Bool.and_self, if_true]
  have e3l := e3.le
  have := stream_eq body 1099511627776 x _ 0 0 0 0 true (put [] 0) e3 (by have := e3.le; omega) rfl rfl (by decide) (.inl rfl)
  rw [show (if true = true then 1 else 0 : UInt64) = 1 from rfl] at this
  rw [this]; cases unbase body 0 0 true <;> simp [put]
/-- what `uuencode` wrote comes back, from the place `a` of the block on -/
theorem start_back (b64 : Bool) (name inp : List UInt8) (hn : 10 ∉ name) {x : List UInt8} {a : UInt64} (hs : x.length < 2 ^ 32) (h : Seg x a (len x) (uu b64 name inp)) :
    start (len' x) x a (len x) = 0 :: inp := by
  by_cases q : b64 = true
  · subst q
    have t : text "====\n" = [61, 61, 61, 61, 10] := by decide
    rw [start_base64 name (coded true inp.length inp ++ [61, 61, 61, 61, 10]) hn hs (h.of_eq (by simp [uu, t])), coded_back _ _ (Nat.le_refl _)]
  have q : b64 = false := by simpa using q
  subst q
  obtain ⟨n, hnx⟩ : ∃ n, len' x = n + 1 := by
    have := h.le; have := h.2.1; have : 0 < (uu false name inp).length := by simp [uu, text]
    exact ⟨len' x - 1, by unfold len'; omega⟩
  have hle := h.le
  have st : start (len' x) x a (len x) = start (n + 1) x a (len x) := by rw [hnx]
  have hne : uu false name inp ≠ [] := by simp [uu, text]
  rw [st, start, if_neg (by simp [h.pos hne])]
  obtain ⟨j, e1, e2, e3⟩ := line_known (a := text "begin 644 " ++ name) (b := coded false inp.length inp ++ ([96] ++ 10 :: text "end\n")) (h.of_eq (by simp [uu, text])) (by simp [text, hn])
  have big : a + 6 < len x := by rw [lt64]; simp [uu, text] at hle ⊢; omega
  have l1 := lit_long 8 x a j 0x61622d6e69676562 _ e2 (by simp [text])
  have l2 := lit_long 8 x a j 0x206e69676562 _ e2 (by simp [text])
  rw [if_neg (Bool.eq_false_iff.1 (rfl : (unpack 8 0x61622d6e69676562).isPrefixOf (text "begin 644 " ++ name) = false))] at l1
  rw [if_pos (show (unpack 8 0x206e69676562).isPrefixOf (text "begin 644 " ++ name) = true from rfl)] at l2
  simp only [e1, l1, l2, big, show ((0 : UInt64) == 1) = false from rfl, decide_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, beq_self_eq_true, Bool.and_self, if_true]
  have e3l := e3.le; simp only [List.length_append] at e3l
  exact go_back _ (len' x) x _ _ inp [0] _ (Nat.le_refl _) (by unfold len'; simp only [List.length_append, List.length_cons, List.length_nil] at e3l; omega) e3
/-- without options or operands, or with `-o -` or `-o /dev/stdout`, the output of `uuencode` comes back -/
theorem uudecode_correct (args : List (List UInt8)) (l : List (UInt8 × List UInt8)) (ha : options [] [111] [] args = some (l, [])) (hv : ∀ v, valueOf 111 l = some v → toStdout v)
    (b64 : Bool) (name inp : List UInt8) (hn : 10 ∉ name) (hf : Fine args [] (uu b64 name inp)) : m (block args [] (uu b64 name inp)) = 0 :: inp := by
  have op := opt_eq (f := 0) (w := 0x6f) (F := []) (W := [111]) hf (packed _ _ (by decide)) (packed _ _ (by decide)) 111
  have hi := stdin_at (show ([] : List (List UInt8)).length = 0 from rfl) hf
  have hb := (block_at hf).1
  have hs := hf.size
  generalize block args [] (uu b64 name inp) = x at *
  simp only [ha, show UInt8.toUInt64 111 = 111 from rfl] at op
  have e : (optOf x 0 0x6f 111).ops = argsEnd x := (op.bad hb (by decide)).2 ⟨l, rfl⟩
  rw [m]
  simp only [e, bne_self_eq_false, Bool.false_eq_true, if_false]
  have ok : ((optOf x 0 0x6f 111).val != 0 && isStdout x (optOf x 0 0x6f 111).val == 0) = false := by
    cases v : valueOf 111 l with
    | none => rw [(op.given).2 v]; rfl
    | some a =>
      obtain ⟨_, a0, j, sj, z⟩ := op.value v (by simp)
      rw [(isStdout_eq sj a0 z).2 (hv a v)]; simp
  rw [ok]
  exact start_back b64 name inp hn hs hi
/-- **base64, any lines**: what is written is `unbase` of what stands behind the `begin-base64` line; without `====` nothing, status 1 -/
theorem uudecode_base64 (name body : List UInt8) (hn : 10 ∉ name) (hf : Fine [] [] (text "begin-base64 644 " ++ name ++ [10] ++ body)) :
    m (block [] [] (text "begin-base64 644 " ++ name ++ [10] ++ body)) = (match unbase body 0 0 true with | some r => 0 :: r | none => [1]) := by
  have op := opt_eq (f := 0) (w := 0x6f) (F := []) (W := [111]) hf (packed _ _ (by decide)) (packed _ _ (by decide)) 111
  have hi := stdin_at (show ([] : List (List UInt8)).length = 0 from rfl) hf
  have hb := (block_at hf).1
  have hs := hf.size
  generalize block [] [] (text "begin-base64 644 " ++ name ++ [10] ++ body) = x at *
  simp only [show options [] [111] [] [] = some (([] : List (UInt8 × List UInt8)), ([] : List (List UInt8))) by simp [options], show UInt8.toUInt64 111 = 111 from rfl] at op
  have e : (optOf x 0 0x6f 111).ops = argsEnd x := (op.bad hb (by decide)).2 ⟨[], rfl⟩
  rw [m]
  simp only [e, bne_self_eq_false, Bool.false_eq_true, if_false]
  rw [show ((optOf x 0 0x6f 111).val != 0 && isStdout x (optOf x 0 0x6f 111).val == 0) = false by rw [(op.given).2 rfl]; rfl]
  exact start_base64 name body hn hs hi
