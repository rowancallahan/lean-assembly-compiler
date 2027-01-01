-- uses: Lit Int Text
/-! The answers: 0 yes, 1 no, 2 a wrong expression. -/
def say (b : Bool) : UInt8 := if b then 0 else 1
def notS (s : UInt8) : UInt8 := if s = 2 then 2 else 1 - s
/-- one argument: is it not empty? -/
def test1 (a : List UInt8) : UInt8 := say (a ≠ [])
def test2 (o a : List UInt8) : UInt8 :=
  if o = text "!" then notS (test1 a) else if o = text "-n" then say (a ≠ []) else if o = text "-z" then say (a = []) else 2
/-- the comparisons of numbers -/
def numberOps : List (List UInt8 × (Int → Int → Bool)) :=
  [(text "-eq", fun a b => a = b), (text "-ne", fun a b => a ≠ b), (text "-lt", fun a b => a < b), (text "-le", fun a b => a ≤ b), (text "-gt", fun a b => a > b), (text "-ge", fun a b => a ≥ b)]
def test3 (a o b : List UInt8) : UInt8 :=
  if o = text "=" ∨ o = text "==" then say (a = b) else if o = text "!=" then say (a ≠ b) else
  -- XCU test: `s1 < s2`, s1 collates before s2; in the C locale that is the order of the bytes
  if o = text "<" then say (a < b) else if o = text ">" then say (b < a) else
  match numberOps.find? fun e => o = e.1 with
  | some e => (match integer a, integer b with | some m, some n => say (e.2 m n) | _, _ => 2)
  | none => if a = text "!" then notS (test2 o b) else if a = text "(" ∧ b = text ")" then test1 o else 2
def spec (args _files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  (match args with
  | [] => 1
  | [a] => test1 a
  | [a, b] => test2 a b
  | [a, b, c] => test3 a b c
  | [a, b, c, d] => if a = text "!" then notS (test3 b c d) else if a = text "(" ∧ d = text ")" then test2 b c else 2
  | _ => 2, [])
theorem IsAt.one {x p a} (h : IsAt x p a) : one x p = (test1 a).toUInt64 := by
  obtain ⟨h0, j, h1, h2⟩ := h
  rw [_root_.one, test1, say]
  cases a with
  | nil => rw [h1.nil_eq, h2]; rfl
  | cons b a => simp only [List.mem_cons, not_or] at h0; rw [h1.cons.2.1, if_neg (by simp [zero8, Ne.symm h0.1])]; rfl
theorem turn_eq : ∀ s : UInt8, turn s.toUInt64 = (notS s).toUInt64 ∨ 2 < s := allBytes (by decide)
theorem small1 (a) : test1 a = 0 ∨ test1 a = 1 := by unfold test1 say; split <;> simp
theorem turn_small (s : UInt8) (h : s = 0 ∨ s = 1 ∨ s = 2) : turn s.toUInt64 = (notS s).toUInt64 := by rcases h with rfl | rfl | rfl <;> decide
theorem small_not (s : UInt8) (h : s = 0 ∨ s = 1 ∨ s = 2) : notS s = 0 ∨ notS s = 1 ∨ notS s = 2 := by rcases h with rfl | rfl | rfl <;> decide
theorem small_say (b : Bool) : say b = 0 ∨ say b = 1 ∨ say b = 2 := by cases b <;> decide
theorem small2 (o a) : test2 o a = 0 ∨ test2 o a = 1 ∨ test2 o a = 2 := by
  unfold test2; split
  · exact small_not _ (small_say _)
  · split
    · exact small_say _
    · split
      · exact small_say _
      · simp
theorem two_eq {x p q o a} (h : IsAt x p o) (h' : IsAt x q a) : two x p q = (test2 o a).toUInt64 := by
  have k1 := h.word 0x21 (text "!") (by decide); have k2 := h.word 0x6e2d (text "-n") (by decide); have k3 := h.word 0x7a2d (text "-z") (by decide)
  simp only [two, k1, k2, k3, h'.one, decide_eq_true_eq, test2]
  have hz : turn (test1 a).toUInt64 = (say (a = [])).toUInt64 := by unfold test1; by_cases q : a = [] <;> simp [q, say] <;> decide
  by_cases q1 : o = text "!"
  · simp only [if_pos q1]; exact turn_small _ (small_say _)
  · simp only [if_neg q1]; by_cases q2 : o = text "-n"
    · simp only [if_pos q2]; rfl
    · simp only [if_neg q2]; by_cases q3 : o = text "-z"
      · simp only [if_pos q3]; exact hz
      · simp only [if_neg q3]; rfl
theorem sameArg_eq (a : List UInt8) : ∀ (n : Nat) (x : List UInt8) (p q i j : UInt64) (b : List UInt8), 0 ∉ a → 0 ∉ b → Seg x p i a → rd x i = 0 → Seg x q j b → rd x j = 0 → a.length < n → sameArg n x p q = if a = b then 1 else 0 := by
  induction a with
  | nil =>
    intro n x p q i j b _ hb h h0 h' h0' hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    cases b with
    | nil => simp [sameArg, h.nil_eq, h0, h'.nil_eq, h0']
    | cons c b => simp only [List.mem_cons, not_or] at hb; simp [sameArg, h.nil_eq, h0, h'.cons.2.1]; intro r; exact absurd ((zero8 c).mp r.symm).symm hb.1
  | cons c a ih =>
    intro n x p q i j b ha hb h h0 h' h0' hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    simp only [List.mem_cons, not_or] at ha
    cases b with
    | nil => simp [sameArg, g2, h'.nil_eq, h0', zero8, Ne.symm ha.1]
    | cons d b =>
      obtain ⟨k1, k2, k3, _⟩ := h'.cons
      simp only [List.mem_cons, not_or] at hb
      rw [sameArg, g2, k2, ih n x _ _ i j b ha.2 hb.2 g3 h0 k3 h0' (by simpa using hn)]
      by_cases hc : c = d
      · subst hc; simp [zero8, Ne.symm ha.1]
      · simp [u8c, hc]
theorem before_eq (a : List UInt8) : ∀ (n : Nat) (x : List UInt8) (p q i j : UInt64) (b : List UInt8), 0 ∉ a → 0 ∉ b → Seg x p i a → rd x i = 0 → Seg x q j b → rd x j = 0 → b.length < n → before n x p q = if a < b then 1 else 0 := by
  induction a with
  | nil =>
    intro n x p q i j b _ hb h h0 h' h0' hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    cases b with
    | nil => simp [before, h'.nil_eq, h0']
    | cons c b =>
      simp only [List.mem_cons, not_or] at hb
      have hc : ¬ c = 0 := Ne.symm hb.1
      have pos : (0 : UInt64) < c.toUInt64 := by
        rw [lt64]; simp; exact Nat.pos_of_ne_zero (fun r => hc (UInt8.toNat_inj.1 r))
      rw [before, h'.cons.2.1, h.nil_eq, h0, if_neg (by simp [zero8, hc]), if_pos pos, if_pos (List.nil_lt_cons _ _)]
  | cons c a ih =>
    intro n x p q i j b ha hb h h0 h' h0' hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    simp only [List.mem_cons, not_or] at ha
    cases b with
    | nil => simp [before, h'.nil_eq, h0']
    | cons d b =>
      obtain ⟨k1, k2, k3, _⟩ := h'.cons
      simp only [List.mem_cons, not_or] at hb
      rw [before, g2, k2, if_neg (by simp [zero8, Ne.symm hb.1]), ih n x _ _ i j b ha.2 hb.2 g3 h0 k3 h0' (by simpa using hn)]
      simp only [lt8, List.cons_lt_cons_iff]
      by_cases q1 : c < d
      · simp [q1]
      · by_cases q2 : d < c
        · have : c ≠ d := fun r => by subst r; exact absurd q2 (UInt8.lt_irrefl c)
          simp [q1, q2, this]
        · have : c = d := UInt8.le_antisymm (UInt8.not_lt.1 q2) (UInt8.not_lt.1 q1)
          simp [this, UInt8.lt_irrefl]
theorem before_at {x p q a b} (h : IsAt x p a) (h' : IsAt x q b) : before 1099511627776 x p q = if a < b then 1 else 0 := by
  obtain ⟨h0, j, h1, h2⟩ := h; obtain ⟨g0, k, g1, g2⟩ := h'
  have l1 : b.length < 1099511627776 := by have := g1.le; omega
  exact before_eq a _ x p q j k b h0 g0 h1 h2 g1 g2 l1
theorem same_at {x p q a b} (h : IsAt x p a) (h' : IsAt x q b) (hp : 0 < p.toNat) : sameArg (len' x) x p q = if a = b then 1 else 0 := by
  obtain ⟨h0, j, h1, h2⟩ := h; obtain ⟨g0, k, g1, g2⟩ := h'
  exact sameArg_eq a _ x p q j k b h0 g0 h1 h2 g1 g2 (by have := h1.le; unfold len'; omega)
theorem three_eq {x p q r a o b} (h1 : IsAt x p a) (h2 : IsAt x q o) (h3 : IsAt x r b) (hp : 0 < p.toNat) : three x p q r = (test3 a o b).toUInt64 := by
  have k1 := h2.word 0x3d (text "=") (by decide); have k2 := h2.word 0x3d3d (text "==") (by decide); have k3 := h2.word 0x3d21 (text "!=") (by decide)
  have e1 := h2.word 0x71652d (text "-eq") (by decide); have e2 := h2.word 0x656e2d (text "-ne") (by decide); have e3 := h2.word 0x746c2d (text "-lt") (by decide)
  have e4 := h2.word 0x656c2d (text "-le") (by decide); have e5 := h2.word 0x74672d (text "-gt") (by decide); have e6 := h2.word 0x65672d (text "-ge") (by decide)
  have f1 := h1.word 0x21 (text "!") (by decide); have f2 := h1.word 0x28 (text "(") (by decide); have f3 := h3.word 0x29 (text ")") (by decide)
  have hsame := same_at h1 h3 hp
  have k4 := h2.word 0x3c (text "<") (by decide); have k5 := h2.word 0x3e (text ">") (by decide)
  have hlt := before_at h1 h3; have hgt := before_at h3 h1
  -- the comparison number `k` is `f`
  have num : ∀ (k : UInt64) (f : Int → Int → Bool), (∀ (m n : UInt64), m ≠ 0 → n ≠ 0 → cmpNum k m n = (say (f ((m.toNat : Int) - 2199023255552) ((n.toNat : Int) - 2199023255552))).toUInt64) → (∀ m n, m = 0 ∨ n = 0 → cmpNum k m n = 2) →
      cmpNum k (int x p) (int x r) = (match integer a, integer b with | some m, some n => say (f m n) | _, _ => 2).toUInt64 := by
    intro k f hf hz
    obtain ⟨a0, j, a1, a2⟩ := h1; obtain ⟨b0, j', b1, b2⟩ := h3
    have i1 := int_eq a0 a1 a2; have i2 := int_eq b0 b1 b2
    cases v1 : integer a with
    | none => rw [v1] at i1; rw [hz _ _ (.inl i1)]; rfl
    | some m => cases v2 : integer b with
      | none => rw [v2] at i2; rw [hz _ _ (.inr i2)]; rfl
      | some n =>
        rw [v1] at i1; rw [v2] at i2
        rw [hf _ _ (fun q => by rw [q] at i1; simp at i1; omega) (fun q => by rw [q] at i2; simp at i2; omega), i1.1, i2.1]
        simp only []; congr 3 <;> omega
  have hz : ∀ k m n : UInt64, m = 0 ∨ n = 0 → cmpNum k m n = 2 := by intro k m n h; rw [cmpNum, if_pos (by simpa using h)]
  have hn : ∀ m n : UInt64, m ≠ 0 → n ≠ 0 → (m == 0 || n == 0) = false := by intro m n h h'; simp [h, h']
  have c1 := num 1 (fun a b => a = b) (fun m n hm hn' => by simp only [cmpNum, hn m n hm hn', say]; by_cases q : m = n <;> simp [q, ← UInt64.toNat_inj] <;> (first | done | (rw [← UInt64.toNat_inj] at q; rw [if_neg (by omega)]; rfl))) (hz 1)
  have c2 := num 2 (fun a b => a ≠ b) (fun m n hm hn' => by simp only [cmpNum, hn m n hm hn', say]; by_cases q : m = n <;> simp [q, ← UInt64.toNat_inj] <;> (first | done | (rw [← UInt64.toNat_inj] at q; rw [if_neg (by omega)]; rfl))) (hz 2)
  have c3 := num 3 (fun a b => a < b) (fun m n hm hn' => by simp only [cmpNum, hn m n hm hn', say, lt64]; by_cases q : m.toNat < n.toNat <;> simp [q] <;> (first | done | (rw [if_pos (by omega)]; rfl) | (rw [if_neg (by omega)]; rfl))) (hz 3)
  have c4 := num 4 (fun a b => a ≤ b) (fun m n hm hn' => by simp only [cmpNum, hn m n hm hn', say, UInt64.le_iff_toNat_le]; by_cases q : m.toNat ≤ n.toNat <;> simp [q] <;> (first | done | (rw [if_pos (by omega)]; rfl) | (rw [if_neg (by omega)]; rfl))) (hz 4)
  have c5 := num 5 (fun a b => a > b) (fun m n hm hn' => by simp only [cmpNum, hn m n hm hn', say, lt64]; by_cases q : n.toNat < m.toNat <;> simp [q] <;> (first | done | (rw [if_pos (by omega)]; rfl) | (rw [if_neg (by omega)]; rfl))) (hz 5)
  have c6 := num 6 (fun a b => a ≥ b) (fun m n hm hn' => by simp only [cmpNum, hn m n hm hn', say, UInt64.le_iff_toNat_le]; by_cases q : n.toNat ≤ m.toNat <;> simp [q] <;> (first | done | (rw [if_pos (by omega)]; rfl) | (rw [if_neg (by omega)]; rfl))) (hz 6)
  simp only [three, cmpOp, k1, k2, k3, k4, k5, hlt, hgt, e1, e2, e3, e4, e5, e6, f1, f2, f3, hsame, two_eq h2 h3, h2.one, test3, numberOps, List.find?, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases q1 : o = text "=" ∨ o = text "=="
  · rw [if_pos q1, if_pos q1]; by_cases q : a = b <;> simp [q, yes, say]
  · rw [if_neg q1, if_neg q1]
    by_cases q2 : o = text "!="
    · rw [if_pos q2, if_pos q2]; by_cases q : a = b <;> simp [q, say]
    · rw [if_neg q2, if_neg q2]
      by_cases l1 : o = text "<"
      · rw [if_pos l1, if_pos l1]; by_cases q : a < b <;> simp [q, yes, say]
      rw [if_neg l1, if_neg l1]
      by_cases l2 : o = text ">"
      · rw [if_pos l2, if_pos l2]; by_cases q : b < a <;> simp [q, yes, say]
      rw [if_neg l2, if_neg l2]
      by_cases p1 : o = text "-eq"
      · simp only [p1, if_true, decide_true]; exact c1
      · by_cases p2 : o = text "-ne"
        · simp only [p1, p2, if_true, if_false, decide_true, decide_false]; exact c2
        · by_cases p3 : o = text "-lt"
          · simp only [p1, p2, p3, if_true, if_false, decide_true, decide_false]; exact c3
          · by_cases p4 : o = text "-le"
            · simp only [p1, p2, p3, p4, if_true, if_false, decide_true, decide_false]; exact c4
            · by_cases p5 : o = text "-gt"
              · simp only [p1, p2, p3, p4, p5, if_true, if_false, decide_true, decide_false]; exact c5
              · by_cases p6 : o = text "-ge"
                · simp only [p1, p2, p3, p4, p5, p6, if_true, if_false, decide_true, decide_false]; exact c6
                · simp only [p1, p2, p3, p4, p5, p6, if_false, decide_false, bne_self_eq_false, Bool.false_eq_true]
                  by_cases r1 : a = text "!"
                  · rw [if_pos r1, if_pos r1]; exact turn_small _ (small2 _ _)
                  · rw [if_neg r1, if_neg r1]; by_cases r2 : a = text "(" ∧ b = text ")"
                    · rw [if_pos r2, if_pos r2]
                    · rw [if_neg r2, if_neg r2]; rfl
theorem small3 (a o b) : test3 a o b = 0 ∨ test3 a o b = 1 ∨ test3 a o b = 2 := by
  unfold test3; split
  · exact small_say _
  · split
    · exact small_say _
    split
    · exact small_say _
    split
    · exact small_say _
    · split
      · split
        · exact small_say _
        · simp
      · split
        · exact small_not _ (small2 _ _)
        · split
          · exact small_say _
          · simp
theorem test_correct : Correct m spec 0 := by
  intro args fs inp hf h
  obtain ⟨h1, _, h3⟩ := block_at h
  have h0 := h.zero; have hc := h.count
  generalize block args fs inp = x at *
  have put1 : ∀ s : UInt8, put [] s.toUInt64 = [s] := fun s => by simp [put]
  have k : ∀ n : UInt64, n.toNat = args.length → rd x 0 = n := fun n hn => UInt64.toNat_inj.1 (by omega)
  rw [m]
  match args, h1, h3, h0, hc, k with
  | [], _, _, _, _, k => simp [k 0 rfl, put, spec]
  | [a], h1, _, h0, _, k =>
    have g1 := (atArg h1 (h0 a (by simp))).1
    simp only [k 1 rfl, g1.one]; exact put1 _
  | [a, b], h1, _, h0, _, k =>
    obtain ⟨g1, h1⟩ := atArg h1 (h0 a (by simp)); have g2 := (atArg h1 (h0 b (by simp))).1
    simp only [k 2 rfl, two_eq g1 g2]; exact put1 _
  | [a, b, c], h1, _, h0, _, k =>
    obtain ⟨g1, h1⟩ := atArg h1 (h0 a (by simp)); obtain ⟨g2, h1⟩ := atArg h1 (h0 b (by simp)); have g3 := (atArg h1 (h0 c (by simp))).1
    simp only [k 3 rfl, three_eq g1 g2 g3 (by decide)]; exact put1 _
  | [a, b, c, d], h1, _, h0, _, k =>
    obtain ⟨g1, h1'⟩ := atArg h1 (h0 a (by simp)); obtain ⟨g2, h2⟩ := atArg h1' (h0 b (by simp)); obtain ⟨g3, h3⟩ := atArg h2 (h0 c (by simp)); have g4 := (atArg h3 (h0 d (by simp))).1
    have f1 := g1.word 0x21 (text "!") (by decide); have f2 := g1.word 0x28 (text "(") (by decide); have f3 := g4.word 0x29 (text ")") (by decide)
    have hp : 0 < (argEnd (len' x) x 1 + 1).toNat := by
      have l1 := (arg_step h1 (h0 a (by simp))).1.le; rw [num_succ _ (by omega)]; omega
    simp only [k 4 rfl, three_eq g2 g3 g4 hp, two_eq g2 g3, f1, f2, f3, turn_small _ (small3 _ _ _), Bool.and_eq_true, decide_eq_true_eq]
    by_cases q1 : a = text "!"
    · simp only [if_pos q1, spec]; simp [put]
    · by_cases q2 : a = text "(" ∧ d = text ")"
      · simp only [if_neg q1, if_pos q2, spec]; simp [put]
      · simp only [if_neg q1, if_neg q2, spec]; simp [put]
  | a :: b :: c :: d :: e :: as, _, h3, _, _, _ =>
    simp only [List.length_cons] at h3
    have q : ∀ n : UInt64, n.toNat < 5 → (rd x 0 == n) = false := fun n hn => by simp; intro r; rw [r] at h3; omega
    simp only [q 0 (by decide), q 1 (by decide), q 2 (by decide), q 3 (by decide), Bool.false_eq_true, if_false]
    rw [if_pos (by have := q 4 (by decide); simpa using this)]; rfl
