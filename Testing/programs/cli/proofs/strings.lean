-- uses: Text NumOpt
/-- a character that can be seen, a space or a tab -/
def printable (b : UInt8) : Bool := b == 9 || 32 ≤ b && b < 127
/-- the pieces of a text between the other characters -/
def pieces (p : List UInt8) : List UInt8 → List (List UInt8)
  | [] => [p]
  | b :: l => if printable b then pieces (p ++ [b]) l else p :: pieces [] l
def digit (d : Nat) : UInt8 := if d < 10 then (48 + d).toUInt8 else (87 + d).toUInt8
/-- `n` in the base `b`, small letters -/
def inBase (b n : Nat) : List UInt8 := if h : 2 ≤ b ∧ b ≤ n then inBase b (n / b) ++ [digit (n % b)] else [digit n]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)
/-- `-t`: `d`, `o` or `x` -/
def baseOf : Option (List UInt8) → Option Nat
  | none => some 0
  | some a => if a = [100] then some 10 else if a = [111] then some 8 else if a = [120] then some 16 else none
/-- each piece with the place where it starts: one other character is between two pieces -/
def placed (o : Nat) : List (List UInt8) → List (Nat × List UInt8)
  | [] => []
  | p :: ps => (o, p) :: placed (o + p.length + 1) ps
/-- the piece, behind its place if a base is given -/
def line (b : Nat) (r : Nat × List UInt8) : List UInt8 := (if b = 0 then [] else inBase b r.1 ++ [32]) ++ r.2 ++ [10]
/-- 110 is `n`, 97 `a`, 116 `t` -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match only (options [97] [110, 116] [] args) with
  | none => (1, [])
  | some l => match numberTo (2 ^ 40) 4 (valueOf 110 l), baseOf (valueOf 116 l) with
    | some k, some b => (0, ((placed 0 (pieces [] inp)).filter fun r => k ≤ r.2.length).flatMap (line b))
    | _, _ => (1, [])
theorem printable_eq : ∀ b : UInt8, (b.toUInt64 == 9 || decide (32 ≤ b.toUInt64) && decide (b.toUInt64 < 127)) = printable b := allBytes (by decide)
/-- a text is printable to the end, or up to a character that is not -/
theorem cases_eq (l : List UInt8) : l.all printable ∨ ∃ a c b, l = a ++ c :: b ∧ a.all printable ∧ ¬ printable c := by
  induction l with
  | nil => exact .inl rfl
  | cons c l ih =>
    by_cases hc : printable c
    · rcases ih with h | ⟨a, d, b, h1, h2, h3⟩
      · exact .inl (by simp [hc] at h ⊢; exact h)
      · exact .inr ⟨c :: a, d, b, by simp [h1], by simp [hc] at h2 ⊢; exact h2, h3⟩
    · exact .inr ⟨[], c, l, rfl, rfl, hc⟩
theorem pieces_all (a : List UInt8) (h : a.all printable) : ∀ p, pieces p a = [p ++ a] := by
  induction a with
  | nil => intro p; simp [pieces]
  | cons b a ih => intro p; simp at h; rw [pieces, if_pos h.1, ih (by simpa using h.2)]; simp
theorem pieces_cut (a : List UInt8) (c : UInt8) (b : List UInt8) (h : a.all printable) (hc : ¬ printable c) : ∀ p, pieces p (a ++ c :: b) = (p ++ a) :: pieces [] b := by
  induction a with
  | nil => intro p; simp [pieces, hc]
  | cons d a ih => intro p; simp at h; rw [List.cons_append, pieces, if_pos h.1, ih (by simpa using h.2)]; simp
theorem textEnd_eq (a : List UInt8) (ha : a.all printable) : ∀ (n : Nat) (x : List UInt8) (i j e : UInt64), Seg x i j a → (j = e ∨ j < e ∧ ∃ c, rd x j = c.toUInt64 ∧ ¬ printable c) → a.length ≤ n → textEnd n x i e = j := by
  induction a with
  | nil =>
    intro n x i j e h h' _; cases h.nil_eq
    cases n with
    | zero => rfl
    | succ n =>
      rcases h' with rfl | ⟨h1, c, h2, h3⟩
      · simp [textEnd]
      · rw [textEnd, if_neg (by rw [h2, printable_eq]; simp [h3])]
  | cons b a ih =>
    intro n x i j e h h' hn
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      have hie : i < e := by rcases h' with rfl | ⟨h4, _⟩ <;> simp only [lt64] at * <;> omega
      simp only [List.all_cons, Bool.and_eq_true] at ha
      rw [textEnd, if_pos (by rw [h2, printable_eq]; simp [hie, ha.1]), ih ha.2 n x _ j e h3 h' (by simpa using hn)]
theorem digitsIn_eq (x : List UInt8) (b : UInt64) (hb : 2 ≤ b.toNat) (hb' : b.toNat ≤ 16) (n : Nat) : ∀ (v : UInt64) (o : List UInt8), v.toNat < 2 ^ n → 0 < n → digitsIn n x v b o = o ++ inBase b.toNat v.toNat := by
  have dg : ∀ d : UInt64, d.toNat < 16 → (if d < 10 then 48 + d else 87 + d).toUInt8 = digit d.toNat := by
    intro d hd
    have e : (d < 10) ↔ d.toNat < 10 := by rw [lt64]; rfl
    unfold digit
    by_cases q : d.toNat < 10
    · rw [if_pos (e.2 q), if_pos q, ← UInt8.toNat_inj, UInt64.toNat_toUInt8, UInt64.toNat_add]; simp [Nat.toUInt8] <;> omega
    · rw [if_neg (fun r => q (e.1 r)), if_neg q, ← UInt8.toNat_inj, UInt64.toNat_toUInt8, UInt64.toNat_add]; simp [Nat.toUInt8] <;> omega
  induction n with
  | zero => intro v o _ h; omega
  | succ n ih =>
    intro v o h _
    rw [digitsIn, inBase]
    by_cases q : v < b
    · have q' : ¬ (2 ≤ b.toNat ∧ b.toNat ≤ v.toNat) := by rw [lt64] at q; omega
      simp only [if_pos q, dif_neg q', put_eq]
      rw [dg v (by rw [lt64] at q; omega)]
    · have q' : 2 ≤ b.toNat ∧ b.toNat ≤ v.toNat := by rw [lt64] at q; omega
      have e1 : (v / b).toNat = v.toNat / b.toNat := UInt64.toNat_div _ _
      have e2 : (v % b).toNat = v.toNat % b.toNat := UInt64.toNat_mod _ _
      have half : v.toNat / b.toNat ≤ v.toNat / 2 := Nat.div_le_div_left hb (by decide)
      have n0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with z | z
        · subst z; omega
        · exact z
      simp only [if_neg q, dif_pos q', put_eq]
      rw [ih (v / b) o (by rw [e1]; rw [Nat.pow_succ] at h; omega) n0, dg (v % b) (by rw [e2]; have := Nat.mod_lt v.toNat (show 0 < b.toNat by omega); omega), e1, e2, List.append_assoc]
theorem go_eq (k b s : UInt64) (hk : 0 < k.toNat) (hb : b = 0 ∨ 2 ≤ b.toNat ∧ b.toNat ≤ 16) (N : Nat) : ∀ (l : List UInt8), l.length ≤ N → ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (o : List UInt8), Seg x i e l → l.length ≤ n → s.toNat ≤ i.toNat →
    go n x k b s i e o = o ++ ((placed (i.toNat - s.toNat) (pieces [] l)).filter fun r => k.toNat ≤ r.2.length).flatMap (line b.toNat) := by
  have none : ∀ (n x i o), go n x k b s i i o = o := fun n x i o => by cases n <;> simp [go]
  have empty : ∀ off, ((placed off (pieces [] [])).filter fun r => k.toNat ≤ r.2.length).flatMap (line b.toNat) = [] := by
    intro off; simp [pieces, placed]; omega
  induction N with
  | zero =>
    intro l hl n x i e o h _ _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases h.nil_eq; rw [none, empty, List.append_nil]
  | succ N ih =>
    intro l hl n x i e o h hn hs
    by_cases h0 : l = []
    · subst h0; cases h.nil_eq; rw [none, empty, List.append_nil]
    · cases n with
      | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) h0
      | succ n =>
        rw [go, if_pos (h.pos h0)]
        have place : (i - s).toNat = i.toNat - s.toNat := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hs)]
        have one : ∀ j a, Seg x i j a → (if j - i < k then o else put (copy (len' x) x i j (if b == 0 then o else put (digitsIn 64 x (i - s) b o) 32)) 10)
            = o ++ ([(i.toNat - s.toNat, a)].filter fun r => k.toNat ≤ r.2.length).flatMap (line b.toNat) := by
          intro j a ha
          have : j - i < k ↔ ¬ k.toNat ≤ a.length := by rw [lt64, ha.size]; omega
          have front : (if b == 0 then o else put (digitsIn 64 x (i - s) b o) 32) = o ++ (if b.toNat = 0 then [] else inBase b.toNat (i.toNat - s.toNat) ++ [32]) := by
            rcases hb with rfl | hb
            · simp
            · have b0 : ¬ b = 0 := fun q => by subst q; simp at hb
              have bn : ¬ b.toNat = 0 := by omega
              rw [if_neg (by simpa using b0), if_neg bn, digitsIn_eq x b hb.1 hb.2 64 (i - s) o (UInt64.toNat_lt _) (by decide), place, put_eq, List.append_assoc]; rfl
          rw [front, copy_all ha]; by_cases q : k.toNat ≤ a.length <;> simp [this, q, put, line]
        rcases cases_eq l with ha | ⟨a, c, bb, rfl, ha, hc⟩
        · have hj := textEnd_eq l ha (len' x) x i e e h (.inl rfl) h.fuel
          simp only [hj, one e l h, pieces_all l ha, nextLine, show ¬ e < e by simp [lt64], if_false, none, List.nil_append, placed]
        · obtain ⟨j, j1, j2⟩ := h.append
          obtain ⟨g1, g2, g3, g4⟩ := j2.cons
          have hj := textEnd_eq a ha (len' x) x i j e j1 (.inr ⟨g1, c, g2, hc⟩) j1.fuel
          simp only [hj, one j a j1, pieces_cut a c bb ha hc, nextLine, g1, if_true, List.nil_append, placed]
          simp at hl hn
          have := j1.le
          have next : (j + 1).toNat - s.toNat = i.toNat - s.toNat + a.length + 1 := by omega
          rw [ih bb (by omega) n x _ e _ g3 (by omega) (by omega), next, List.append_assoc]
          simp only [List.filter_cons, List.filter_nil]; split <;> simp
theorem strings_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have ops := fun q => opt_eq (f := 0x61) (w := 0x6e74) (F := [97]) (W := [110, 116]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have op := ops 110; have opt := ops 116
  have hi := stdin_at hf h
  have hb := (block_at h).1
  generalize block args fs inp = x at *
  rw [m, spec]
  rcases op.start hb (by decide) with ⟨l, ho, h1⟩ | ⟨h1, h2⟩
  · rw [ho] at op opt ⊢
    have hn := numOpt_eq 110 4 (by decide) op
    simp only [show UInt8.toUInt64 110 = 110 from rfl, show UInt8.toUInt64 116 = 116 from rfl] at hn h1 opt
    simp only [h1, bne_self_eq_false, Bool.false_or, only]
    -- the letter of `-t`
    have letter : ∃ c : UInt64, (if (optOf x 0x61 0x6e74 116).val == 0 then 0 else if rd x (optOf x 0x61 0x6e74 116).val != 0 && rd x ((optOf x 0x61 0x6e74 116).val + 1) == 0 then rd x (optOf x 0x61 0x6e74 116).val else 1) = c ∧
        (match baseOf (valueOf 116 l) with
          | some b => ∃ bb : UInt64, bb.toNat = b ∧ (bb = 0 ∨ 2 ≤ bb.toNat ∧ bb.toNat ≤ 16) ∧ ¬ (c != 0 && c != 100 && c != 111 && c != 120) = true ∧ (if c == 100 then 10 else if c == 111 then 8 else if c == 120 then 16 else 0) = bb
          | none => (c != 0 && c != 100 && c != 111 && c != 120) = true) := by
      refine ⟨_, rfl, ?_⟩
      cases v : valueOf 116 l with
      | none => simp only [opt.given.2 v, baseOf, beq_self_eq_true, if_true]; exact ⟨0, rfl, .inl rfl, by decide, by decide⟩
      | some a =>
        obtain ⟨z2, z3, j, z4, z5⟩ := Right.value opt v (by decide)
        simp only [if_neg (show ¬ ((optOf x 0x61 0x6e74 116).val == 0) = true by simpa using z2)]
        generalize (optOf x 0x61 0x6e74 116).val = p at *
        cases a with
        | nil =>
          have : rd x p = 0 := by rw [z4.nil_eq]; exact z5
          simp only [this, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false, baseOf, reduceCtorEq]
          decide
        | cons d a =>
          obtain ⟨_, g2, g3, _⟩ := z4.cons
          have z3' : d ≠ 0 ∧ 0 ∉ a := by simp at z3; exact ⟨Ne.symm z3.1, z3.2⟩
          have nxt : rd x (p + 1) = 0 ↔ a = [] := by
            cases a with
            | nil => cases g3.nil_eq; simp [z5]
            | cons f a =>
              have : f ≠ 0 := fun q => z3'.2 (by simp [q])
              simp [g3.cons.2.1, zero8, this]
          cases a with
          | cons f a =>
            have q : (rd x (p + 1) == 0) = false := by simpa using fun q => by simpa using nxt.1 q
            simp only [baseOf, List.cons.injEq, reduceCtorEq, and_false, if_false, q, Bool.and_false, Bool.false_eq_true]
            decide
          | nil =>
            have d0 : (rd x p != 0) = true := by
              have e : (d.toUInt64 = 0) = (d = 0) := u8c d 0
              simpa [g2, e] using z3'.1
            simp only [d0, Bool.true_and, nxt.2 rfl, beq_self_eq_true, if_true, g2, baseOf, List.cons.injEq, and_true]
            have e1 : (d.toUInt64 = 100) = (d = 100) := u8c d 100
            have e2 : (d.toUInt64 = 111) = (d = 111) := u8c d 111
            have e3 : (d.toUInt64 = 120) = (d = 120) := u8c d 120
            have e0 : (d.toUInt64 = 0) = (d = 0) := u8c d 0
            by_cases q1 : d = 100
            · subst q1; exact ⟨10, rfl, .inr (by decide), by decide, by decide⟩
            by_cases q2 : d = 111
            · subst q2; exact ⟨8, rfl, .inr (by decide), by decide, by decide⟩
            by_cases q3 : d = 120
            · subst q3; exact ⟨16, rfl, .inr (by decide), by decide, by decide⟩
            simp only [if_neg q1, if_neg q2, if_neg q3]
            simp [bne_iff_ne, e0, e1, e2, e3, q1, q2, q3, z3'.1]
    obtain ⟨c, ec, hc⟩ := letter
    rcases numberTo_eq (M := 1099511627776) (by decide) hn with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2⟩
    · rw [a4, show numberTo (2 ^ 40) 4 (valueOf 110 l) = _ from a1, if_neg (by simp)]
      simp only [ec]
      cases vb : baseOf (valueOf 116 l) with
      | none => rw [vb] at hc; rw [if_pos hc]; rfl
      | some b =>
        rw [vb] at hc
        obtain ⟨bb, e1, e2, e3, e4⟩ := hc
        rw [if_neg e3, e4, go_eq _ bb _ a2 e2 _ inp (Nat.le_refl _) _ x _ _ _ hi hi.fuel (Nat.le_refl _), Nat.sub_self, e1]; rfl
    · rw [a2, show numberTo (2 ^ 40) 4 (valueOf 110 l) = _ from a1]; rfl
  · rw [show UInt8.toUInt64 110 = 110 from rfl] at h1
    have : only (options [97] [110, 116] [] args) = none := h2
    rw [if_pos (by simp only [h1, Bool.true_or]), this]; rfl
