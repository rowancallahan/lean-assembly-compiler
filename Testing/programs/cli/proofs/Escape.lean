-- uses: Text Lit Opts
/-! C escapes in an argument, and lib/Escape.lean writes them so. -/
def octal (c : UInt8) : Bool := 48 ≤ c && c ≤ 55
def byLetter (c : UInt8) : Option UInt8 := [(92, 92), (97, 7), (98, 8), (102, 12), (110, 10), (114, 13), (116, 9), (118, 11), (39, 39), (34, 34), (63, 63)].lookup c
def digit8 (c : UInt8) : Nat := c.toNat - 48
def hexDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57 || 97 ≤ c && c ≤ 102 || 65 ≤ c && c ≤ 70
def value16 (c : UInt8) : Nat := if c ≤ 57 then c.toNat - 48 else if 97 ≤ c then c.toNat - 87 else c.toNat - 55
/-- the value of hex digits, modulo 256 -/
def valueHex (ds : List UInt8) (v : Nat) : Nat := ds.foldl (fun v c => (v * 16 + value16 c) % 256) v
/-- ISO C, string literals (without universal character names): `\\ \' \" \? \a \b \f \n \r \t \v`, one to three octal digits,
`x` and hex digits; a `\` before anything else stays. The optional `\c` of XCU gettext is not there. The text ends at a byte 0 (`ends`) -/
def unescape : List UInt8 → List UInt8
  | [] => []
  | c :: l => if c ≠ 92 then c :: unescape l else match l with
    | [] => [92]
    | d :: l1 => if octal d then (match l1 with
        | [] => [(digit8 d).toUInt8]
        | e :: l2 => if octal e then (match l2 with
            | [] => [(digit8 d * 8 + digit8 e).toUInt8]
            | f :: l3 => if octal f then ((digit8 d * 8 + digit8 e) * 8 + digit8 f).toUInt8 :: unescape l3 else (digit8 d * 8 + digit8 e).toUInt8 :: unescape (f :: l3))
          else (digit8 d).toUInt8 :: unescape (e :: l2))
      else if d = 120 ∧ l1.head?.any hexDigit = true then (valueHex (l1.takeWhile hexDigit) 0).toUInt8 :: unescape (l1.dropWhile hexDigit)
      else match byLetter d with
        | some r => r :: unescape l1
        | none => 92 :: unescape (d :: l1)
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals (have := (List.dropWhile_sublist (l := l1) hexDigit).length_le; omega)
theorem oct_byte : ∀ c : UInt8, (isOct c.toUInt64 == 1) = octal c ∧ (isOct c.toUInt64 == 0) = !octal c := allBytes (by decide)
theorem letter_byte : ∀ c : UInt8, letterOf c.toUInt64 = (byLetter c).elim 0 (·.toUInt64) ∧ byLetter c ≠ some 0 := allBytes (by decide)
theorem oct_nat (c : UInt8) (h : octal c = true) : (c.toUInt64 - 48).toNat = digit8 c ∧ digit8 c < 8 := by
  simp only [octal, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h
  constructor
  · rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp [digit8]
  · simp only [digit8]; omega
theorem put_nat (o : List UInt8) (v : UInt64) (n : Nat) (h : v.toNat = n) : put o v = o ++ [n.toUInt8] := by
  have : v.toUInt8 = n.toUInt8 := UInt8.toNat_inj.1 (by simp [h, Nat.toUInt8])
  simp [put, this]
theorem hex_byte : ∀ c : UInt8, (decide (hexOf c.toUInt64 < 16) = hexDigit c) ∧ (hexDigit c = true → (hexOf c.toUInt64).toNat = value16 c ∧ value16 c < 16) := allBytes (by decide)
theorem hex_eq (x : List UInt8) {j} (h0 : rd x j = 0) (l : List UInt8) : ∀ (n : Nat) (i v : UInt64), 0 ∉ l → Seg x i j l → l.length < n → v.toNat < 256 →
    Seg x (hexEnd n x i) j (l.dropWhile hexDigit) ∧ (hexByte n x i v).toNat = valueHex (l.takeWhile hexDigit) v.toNat := by
  have zero : ¬ hexOf 0 < 16 := by decide
  induction l with
  | nil =>
    intro n i v _ h hn _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have z : rd x i = 0 := by rw [h.nil_eq, h0]
    rw [hexEnd, hexByte, z, if_neg zero, if_neg zero]; exact ⟨h, rfl⟩
  | cons c l ih =>
    intro n i v hz h hn hv
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨_, g2, g3, _⟩ := h.cons
    obtain ⟨c1, c2⟩ := hex_byte c
    rw [hexEnd, hexByte, g2]
    by_cases q : hexOf c.toUInt64 < 16
    · have d : hexDigit c = true := by rw [← c1]; exact decide_eq_true q
      obtain ⟨v1, v2⟩ := c2 d
      have nv : ((v * 16 + hexOf c.toUInt64) &&& 255).toNat = (v.toNat * 16 + value16 c) % 256 := by
        rw [UInt64.toNat_and, UInt64.toNat_add, UInt64.toNat_mul, v1]
        simp only [UInt64.reduceToNat]
        rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
      have := ih n (i + 1) _ (fun w => hz (List.mem_cons_of_mem _ w)) g3 (by simpa using hn) (by rw [nv]; omega)
      rw [if_pos q, if_pos q, List.dropWhile_cons_of_pos d, List.takeWhile_cons_of_pos d]
      refine ⟨this.1, ?_⟩
      rw [this.2, nv]; rfl
    · have d : ¬ hexDigit c = true := by rw [← c1]; simpa using q
      rw [if_neg q, if_neg q, List.dropWhile_cons_of_neg d, List.takeWhile_cons_of_neg d]; exact ⟨h, rfl⟩
/-- up to the first byte 0 -/
def ends (l : List UInt8) : List UInt8 := l.takeWhile (· != 0)
theorem ends_cons (c : UInt8) (l : List UInt8) (h : c ≠ 0) : ends (c :: l) = c :: ends l := by
  simp [ends, h]
theorem ends_nil : ends [] = [] := rfl
/-- the byte `v` is written and the rest follows, unless it is 0 -/
theorem emit {x n p b} (o : List UInt8) (v : UInt64) (k : Nat) (h : v.toNat = k) (e : ∀ o', escape n x p o' = o' ++ ends (unescape b)) :
    (if (v &&& 255 == 0) = true then o else escape n x p (put o v)) = o ++ ends (k.toUInt8 :: unescape b) := by
  have z : (v &&& 255 == 0) = (k.toUInt8 == 0) := by
    have a : (v &&& 255).toNat = k % 256 := by
      rw [UInt64.toNat_and, h]; simp only [UInt64.reduceToNat]
      rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have b : k.toUInt8.toNat = k % 256 := by simp [Nat.toUInt8]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, ← UInt8.toNat_inj, a, b]; rfl
  rw [z]
  by_cases q : k.toUInt8 = 0
  · simp [q, ends]
  · rw [if_neg (by simpa using q), e, put_nat o v k h, ends_cons _ _ q]; simp
theorem escape_eq (x : List UInt8) : ∀ (m : Nat) (a : List UInt8) (n : Nat) (i j : UInt64) (o : List UInt8), a.length ≤ m → 0 ∉ a → Seg x i j a → rd x j = 0 → a.length < n → escape n x i o = o ++ ends (unescape a) := by
  intro m
  induction m with
  | zero =>
    intro a n i j o hm _ h h0 hn
    have : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [escape, h.nil_eq, h0]; simp [unescape, ends]
  | succ m ih =>
    intro a n i j o hm ha h h0 hn
    cases a with
    | nil =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      rw [escape, h.nil_eq, h0]; simp [unescape, ends]
    | cons c l =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
      obtain ⟨_, g2, g3, _⟩ := h.cons
      simp only [List.mem_cons, not_or] at ha
      have cz : (c.toUInt64 == 0) = false := by simp [zero8, Ne.symm ha.1]
      have c92 : (c.toUInt64 != 92) = decide (c ≠ 92) := by
        rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, eqn _ _ (by decide)]; rfl
      simp only [List.length_cons] at hm hn
      have next : ∀ (b : List UInt8) (p : UInt64) (o' : List UInt8), b.length ≤ l.length → 0 ∉ b → Seg x p j b → escape n x p o' = o' ++ ends (unescape b) :=
        fun b p o' hb z s => ih b n p j o' (by omega) z s h0 (by omega)
      rw [escape, unescape.eq_def]
      simp only [g2, cz, Bool.false_eq_true, if_false, c92, decide_eq_true_eq]
      by_cases h92 : c ≠ 92
      · simp only [if_pos h92]; rw [next l (i + 1) _ (Nat.le_refl _) ha.2 g3, ends_cons _ _ (Ne.symm ha.1)]; simp [put]
      simp only [if_neg h92]
      have e2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
      have e3 : i + 2 + 1 = i + 3 := by rw [UInt64.add_assoc]; rfl
      have e4 : i + 3 + 1 = i + 4 := by rw [UInt64.add_assoc]; rfl
      cases l with
      | nil =>
        have d0 : rd x (i + 1) = 0 := by rw [g3.nil_eq, h0]
        have o0 : (isOct 0 == 1) = false := by decide
        have l0 : (letterOf 0 == 0) = true := by decide
        simp only [d0, o0, l0, Bool.false_eq_true, if_false, if_true]
        rw [next [] (i + 1) _ (Nat.le_refl _) (by simp) g3, ends_cons _ _ (by decide)]; simp [put, unescape, ends]
      | cons d l1 =>
        obtain ⟨_, k2, k3, _⟩ := g3.cons
        rw [e2] at k3
        have hd := ha.2; simp only [List.mem_cons, not_or] at hd
        simp only [k2, (oct_byte d).1]
        by_cases od : octal d = true
        · simp only [od, if_true]
          obtain ⟨vd, bd⟩ := oct_nat d od
          cases l1 with
          | nil =>
            have e0 : rd x (i + 2) = 0 := by rw [k3.nil_eq, h0]
            have z0 : (isOct 0 == 0) = true := by decide
            simp only [e0, z0, if_true]
            rw [emit o _ _ vd (fun o' => next [] (i + 2) o' (by simp) (by simp) k3)]; simp [unescape]
          | cons e l2 =>
            obtain ⟨_, m2, m3, _⟩ := k3.cons
            rw [e3] at m3
            have he := hd.2; simp only [List.mem_cons, not_or] at he
            simp only [m2, (oct_byte e).2]
            by_cases oe : octal e = true
            · simp only [oe, Bool.not_true, Bool.false_eq_true, if_false, if_true]
              obtain ⟨ve, be⟩ := oct_nat e oe
              have two : ((d.toUInt64 - 48) * 8 + (e.toUInt64 - 48)).toNat = digit8 d * 8 + digit8 e := by
                rw [UInt64.toNat_add, UInt64.toNat_mul, vd, ve]; simp only [UInt64.reduceToNat]; omega
              cases l2 with
              | nil =>
                have f0 : rd x (i + 3) = 0 := by rw [m3.nil_eq, h0]
                have z0 : (isOct 0 == 0) = true := by decide
                simp only [f0, z0, if_true]
                rw [emit o _ _ two (fun o' => next [] (i + 3) o' (by simp) (by simp) m3)]; simp [unescape]
              | cons f l3 =>
                obtain ⟨_, q2, q3, _⟩ := m3.cons
                rw [e4] at q3
                have hf := he.2
                have hf' := hf; simp only [List.mem_cons, not_or] at hf'
                simp only [q2, (oct_byte f).2]
                by_cases of_ : octal f = true
                · simp only [of_, Bool.not_true, Bool.false_eq_true, if_false, if_true]
                  obtain ⟨vf, bf⟩ := oct_nat f of_
                  have three : (((d.toUInt64 - 48) * 8 + (e.toUInt64 - 48)) * 8 + (f.toUInt64 - 48)).toNat = (digit8 d * 8 + digit8 e) * 8 + digit8 f := by
                    rw [UInt64.toNat_add, UInt64.toNat_mul, two, vf]; simp only [UInt64.reduceToNat]; omega
                  rw [emit o _ _ three (fun o' => next l3 (i + 4) o' (by simp only [List.length_cons]; omega) hf'.2 q3)]
                · have of' : octal f = false := by simpa using of_
                  simp only [of', Bool.not_false, Bool.false_eq_true, if_false, if_true]
                  rw [emit o _ _ two (fun o' => next (f :: l3) (i + 3) o' (by simp only [List.length_cons]; omega) hf m3)]
            · have oe' : octal e = false := by simpa using oe
              simp only [oe', Bool.not_false, Bool.false_eq_true, if_false, if_true]
              rw [emit o _ _ vd (fun o' => next (e :: l2) (i + 2) o' (by simp only [List.length_cons]; omega) hd.2 k3)]
        · have od' : octal d = false := by simpa using od
          simp only [od', Bool.false_eq_true, if_false]
          have hx : (d.toUInt64 == 120 && decide (hexOf (rd x (i + 2)) < 16)) = decide (d = 120 ∧ l1.head?.any hexDigit = true) := by
            have e1 : (d.toUInt64 == 120) = decide (d = 120) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, eqn _ _ (by decide)]; rfl
            have e2 : decide (hexOf (rd x (i + 2)) < 16) = l1.head?.any hexDigit := by
              cases l1 with
              | nil =>
                have : rd x (i + 2) = 0 := by rw [k3.nil_eq, h0]
                rw [this]; rfl
              | cons e l2 =>
                obtain ⟨_, m2, _, _⟩ := k3.cons
                rw [m2, (hex_byte e).1]; rfl
            rw [e1, e2, Bool.decide_and, Bool.decide_eq_true]
          simp only [hx, decide_eq_true_eq]
          by_cases qx : d = 120 ∧ l1.head?.any hexDigit = true
          · simp only [if_pos qx]
            have hl1 : 0 ∉ l1 := hd.2
            have len : l1.length < 1099511627776 := by have := k3.le; omega
            obtain ⟨s1, v1⟩ := hex_eq x h0 l1 1099511627776 (i + 2) 0 hl1 k3 len (by decide)
            have e := emit (x := x) (b := l1.dropWhile hexDigit) (n := n) (p := hexEnd 1099511627776 x (i + 2)) o _ _ v1 (fun o' => next (l1.dropWhile hexDigit) _ o' (by have := (List.dropWhile_sublist (l := l1) hexDigit).length_le; simp only [List.length_cons]; omega)
              (fun w => hl1 ((List.dropWhile_sublist _).mem w)) s1)
            have small : (hexByte 1099511627776 x (i + 2) 0 &&& 255 == 0) = (hexByte 1099511627776 x (i + 2) 0 == 0) := by
              have lt : (hexByte 1099511627776 x (i + 2) 0).toNat < 256 := by
                rw [v1]
                have : ∀ (ds : List UInt8) (v : Nat), v < 256 → valueHex ds v < 256 := by
                  intro ds; induction ds with
                  | nil => exact fun v h => h
                  | cons c ds ih => exact fun v _ => ih _ (Nat.mod_lt _ (by decide))
                exact this _ _ (by decide)
              rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, ← UInt64.toNat_inj, UInt64.toNat_and]
              simp only [UInt64.reduceToNat]
              rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
            rw [small] at e; exact e
          simp only [if_neg qx]
          obtain ⟨lb, l0⟩ := letter_byte d
          cases r : byLetter d with
          | none =>
            rw [r] at lb; have lb : letterOf d.toUInt64 = 0 := lb
            simp only [lb, beq_self_eq_true, if_true]
            rw [next (d :: l1) (i + 1) _ (Nat.le_refl _) ha.2 g3, ends_cons _ _ (by decide)]; simp [put]
          | some w =>
            rw [r] at lb l0; have lb : letterOf d.toUInt64 = w.toUInt64 := lb
            have wz : (w.toUInt64 == 0) = false := by
              have : w ≠ 0 := fun q => l0 (by rw [q])
              simp [zero8, this]
            simp only [lb, wz, Bool.false_eq_true, if_false]
            rw [next l1 (i + 2) _ (by simp) hd.2 k3, ends_cons _ _ (fun q => l0 (by rw [q]))]; simp [put]
/-- the text of an argument, with escapes if `q` is not 0 -/
def textAs (e : Bool) (a : List UInt8) : List UInt8 := if e then ends (unescape a) else a
theorem said_eq {x p a} (h : IsAt x p a) (q : UInt64) (o : List UInt8) : said x q p o = o ++ textAs (q != 0) a := by
  obtain ⟨h0, j, h1, h2⟩ := h
  rw [said, textAs]
  have hl := h1.le
  by_cases c : (q != 0) = true
  · rw [if_pos c, if_pos c]; exact escape_eq x a.length a _ p j o (Nat.le_refl _) h0 h1 h2 (by omega)
  · rw [if_neg c, if_neg c, argEnd_eq a h0 _ x p j h1 h2 h1.fuel, copy_all h1]
/-- a flag is given -/
theorem flag_has {x e F q p l ops} (h : Right x e F q 0 p (some (l, ops))) : (p.val != 0) = has q l := by
  have a : p.val = 0 ↔ valueOf q l = none := by
    obtain ⟨_, _, _, h⟩ := h; cases hv : valueOf q l <;> simp [hv] at h ⊢
    · exact h
    · exact h.1
  cases v : valueOf q l with
  | none => rw [a.2 v]; simp [has, v]
  | some w => simp only [has, v, Option.isSome_some, bne_iff_ne, ne_eq]; exact fun z => by rw [a.1 z] at v; cases v
