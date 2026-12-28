-- uses: Num Place Blocks
/-! ## What page tables mean: Intel SDM volume 3, 4.5, four levels (4-level paging, no reserved address bits assumed below 2^52) -/
/-- 8 bytes of memory, the low one first -/
def word (mem : Nat → UInt8) (a : Nat) : Nat := (List.range 8).foldr (fun i n => (mem (a + i)).toNat + 256 * n) 0
/-- what an address leads to: a place in real memory, and the rights of all levels together -/
structure Page where (place : Nat) (user write exec : Bool)
  deriving DecidableEq
def bit (n e : Nat) : Bool := e / 2 ^ n % 2 = 1
/-- the walk from a table of level `l + 1` at `t`; `none` is a page fault -/
def walk (mem : Nat → UInt8) : Nat → Nat → Nat → Page → Option Page
  | 0, _, _, _ => none
  | l + 1, t, va, r =>
    let e := word mem (t + va / 2 ^ (12 + 9 * l) % 512 * 8)
    let r : Page := ⟨0, r.user && bit 2 e, r.write && bit 1 e, r.exec && !bit 63 e⟩
    if !bit 0 e then none                                                          -- not present
    else if l = 0 ∨ bit 7 e ∧ l ≤ 2 then                                           -- a page, of 4 KiB, 2 MiB or 1 GiB
      if l ≠ 0 ∧ e / 2 ^ 13 % 2 ^ (9 * l - 1) ≠ 0 then none                        -- reserved bits
      else some {r with place := e % 2 ^ 52 / 2 ^ (12 + 9 * l) * 2 ^ (12 + 9 * l) + va % 2 ^ (12 + 9 * l)}
    else if bit 7 e then none                                                      -- reserved in the first table
    else walk mem l (e % 2 ^ 52 / 4096 * 4096) va r
/-- the whole translation: bits 47 to 63 of an address must be the same -/
def translate (mem : Nat → UInt8) (cr3 va : Nat) : Option Page := if va < 2 ^ 47 ∨ 2 ^ 64 - 2 ^ 47 ≤ va ∧ va < 2 ^ 64 then walk mem 4 cr3 va ⟨0, true, true, true⟩ else none

/-! ## What the box should allow -/
notation "MiB" => 1048576
/-- places in real memory: the tables, the supervisor's page, the four areas; and the pages of 2 MiB for work -/
structure Places where (tables boss code input output work pages : Nat)
/-- exactly this, for every address -/
def allowed (p : Places) (va : Nat) : Option Page :=
  if 0x80000000 ≤ va ∧ va < 0x80000000 + 2 * MiB then some ⟨p.code + (va - 0x80000000), true, false, true⟩                                      -- read and execute
  else if 0x81000000 ≤ va ∧ va < 0x81000000 + 2 * MiB then some ⟨p.input + (va - 0x81000000), true, false, false⟩                               -- read
  else if 0x82000000 ≤ va ∧ va < 0x82000000 + 16 * MiB then some ⟨p.output + (va - 0x82000000), true, true, false⟩                              -- read and write
  else if 0x88000000 ≤ va ∧ va < 0x88000000 + p.pages * (2 * MiB) then some ⟨p.work + (va - 0x88000000), true, true, false⟩                     -- read and write
  else if p.boss ≤ va ∧ va < p.boss + 2 * MiB then some ⟨va, false, true, true⟩                                                                 -- not for ring 3
  else none
def Apart (a n b k : Nat) : Prop := a + n ≤ b ∨ b + k ≤ a
instance (a n b k : Nat) : Decidable (Apart a n b k) := inferInstanceAs (Decidable (_ ∨ _))
/-- aligned, not too high, and nothing that ring 3 can reach lies in the tables, in the supervisor's page or in another area -/
structure Places.Good (p : Places) : Prop where
  aligned : p.tables % 4096 = 0 ∧ p.boss % (2 * MiB) = 0 ∧ p.code % (2 * MiB) = 0 ∧ p.input % (2 * MiB) = 0 ∧ p.output % (2 * MiB) = 0 ∧ p.work % (2 * MiB) = 0
  low : p.tables < 2 ^ 51 ∧ p.boss < 2 ^ 31 ∧ p.code < 2 ^ 51 ∧ p.input < 2 ^ 51 ∧ p.output < 2 ^ 51 ∧ p.work < 2 ^ 51 ∧ p.pages ≤ 448
  code : Apart p.code (2 * MiB) p.tables 16384 ∧ Apart p.code (2 * MiB) p.boss (2 * MiB)
  input : Apart p.input (2 * MiB) p.tables 16384 ∧ Apart p.input (2 * MiB) p.boss (2 * MiB) ∧ Apart p.input (2 * MiB) p.code (2 * MiB)
  output : Apart p.output (16 * MiB) p.tables 16384 ∧ Apart p.output (16 * MiB) p.boss (2 * MiB) ∧ Apart p.output (16 * MiB) p.code (2 * MiB) ∧ Apart p.output (16 * MiB) p.input (2 * MiB)
  work : Apart p.work (p.pages * (2 * MiB)) p.tables 16384 ∧ Apart p.work (p.pages * (2 * MiB)) p.boss (2 * MiB) ∧ Apart p.work (p.pages * (2 * MiB)) p.code (2 * MiB) ∧ Apart p.work (p.pages * (2 * MiB)) p.input (2 * MiB) ∧ Apart p.work (p.pages * (2 * MiB)) p.output (16 * MiB)
def Places.write (p : Places) : List UInt8 := be8 p.tables ++ be8 p.boss ++ be8 p.code ++ be8 p.input ++ be8 p.output ++ be8 p.work ++ [.ofNat (p.pages / 256), .ofNat p.pages]
def Places.Small (p : Places) : Prop := p.tables < 2 ^ 64 ∧ p.boss < 2 ^ 64 ∧ p.code < 2 ^ 64 ∧ p.input < 2 ^ 64 ∧ p.output < 2 ^ 64 ∧ p.work < 2 ^ 64 ∧ p.pages < 65536

/-! ## The program: the check -/
def Reads (p : Places) (x : List UInt8) : Prop := (at' x 0).toNat = p.tables ∧ (at' x 1).toNat = p.boss ∧ (at' x 2).toNat = p.code ∧ (at' x 3).toNat = p.input ∧ (at' x 4).toNat = p.output ∧ (at' x 5).toNat = p.work ∧ (big x).toNat = p.pages
theorem reads (p : Places) (h : p.Small) : Reads p p.write := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  have pick : ∀ (i : UInt64) (a : Nat), i.toNat < 2 ^ 32 → a < 2 ^ 64 → (∀ j < 8, p.write.getD (i.toNat * 8 + j) 0 = (be8 a).getD j 0) → (at' p.write i).toNat = a := fun i a k l => at_nat _ i k a l
  refine ⟨pick 0 _ (by decide) h0 ?_, pick 1 _ (by decide) h1 ?_, pick 2 _ (by decide) h2 ?_, pick 3 _ (by decide) h3 ?_, pick 4 _ (by decide) h4 ?_, pick 5 _ (by decide) h5 ?_, ?_⟩
  iterate 6 · intro j hj; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  have r0 : (rd p.write 48).toNat = p.pages / 256 % 256 := rfl
  have r1 : (rd p.write 49).toNat = p.pages % 256 := rfl
  rw [big, ad _ _ (by rw [mu _ _ (by rw [r0]; simp; omega), r0, r1]; simp; omega), mu _ _ (by rw [r0]; simp; omega), r0, r1]; simp only [UInt64.reduceToNat]; omega
theorem far_iff (a n b k : UInt64) (h1 : a.toNat + n.toNat < 2 ^ 64) (h2 : b.toNat + k.toNat < 2 ^ 64) : (far a n b k == 1) = decide (Apart a.toNat n.toNat b.toNat k.toNat) := by
  have e1 := ad a n h1; have e2 := ad b k h2
  unfold far Apart
  by_cases c1 : a + n ≤ b
  · rw [if_pos c1]; rw [UInt64.le_iff_toNat_le, e1] at c1; simp [c1]
  · rw [if_neg c1]; rw [UInt64.le_iff_toNat_le, e1] at c1
    by_cases c2 : b + k ≤ a
    · rw [if_pos c2]; rw [UInt64.le_iff_toNat_le, e2] at c2; simp [c2]
    · rw [if_neg c2]; rw [UInt64.le_iff_toNat_le, e2] at c2; simp [c1, c2]
theorem fit_iff (x : List UInt8) (i : UInt64) : (fit x i == 1) = decide ((at' x i).toNat % (2 * MiB) = 0 ∧ (at' x i).toNat < 2 ^ 51) := by
  unfold fit; simp only [eq' (at' x i % 2097152), UInt64.toNat_mod, UInt64.reduceToNat, decide_eq_true_eq, lt', Nat.reducePow, Nat.reduceMul]
  by_cases a : (at' x i).toNat % 2097152 = 0 <;> by_cases b : (at' x i).toNat < 2251799813685248 <;> simp [a, b]
theorem good_iff (p : Places) (x : List UInt8) (r : Reads p x) : (good x == 1) = true ↔ p.Good := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := r
  unfold good; simp only [eq' (at' x 0 % 4096), fit_iff, UInt64.toNat_mod, r0, r1, r2, r3, r4, r5, UInt64.reduceToNat, ← Bool.decide_and, decide_eq_true_eq]
  by_cases A : ((((p.tables % 4096 = 0 ∧ p.boss % (2 * MiB) = 0 ∧ p.boss < 2 ^ 51) ∧ p.code % (2 * MiB) = 0 ∧ p.code < 2 ^ 51) ∧ p.input % (2 * MiB) = 0 ∧ p.input < 2 ^ 51) ∧ p.output % (2 * MiB) = 0 ∧ p.output < 2 ^ 51) ∧ p.work % (2 * MiB) = 0 ∧ p.work < 2 ^ 51
  case neg =>
    rw [if_neg A]
    exact ⟨fun h => absurd h (by decide), fun g => absurd ⟨⟨⟨⟨⟨g.aligned.1, g.aligned.2.1, by have := g.low.2.1; omega⟩, g.aligned.2.2.1, g.low.2.2.1⟩, g.aligned.2.2.2.1, g.low.2.2.2.1⟩, g.aligned.2.2.2.2.1, g.low.2.2.2.2.1⟩, g.aligned.2.2.2.2.2, g.low.2.2.2.2.2.1⟩ A⟩
  rw [if_pos A]
  obtain ⟨⟨⟨⟨⟨a0, a1, l1⟩, a2, l2⟩, a3, l3⟩, a4, l4⟩, a5, l5⟩ := A
  by_cases B : p.tables < 2 ^ 51 ∧ p.boss < 2 ^ 31 ∧ p.pages ≤ 448
  case neg =>
    refine ⟨fun h => ?_, fun g => absurd ⟨g.low.1, g.low.2.1, g.low.2.2.2.2.2.2⟩ B⟩
    split at h
    · rename_i k; simp only [Bool.and_eq_true, decide_eq_true_eq, lt', UInt64.le_iff_toNat_le, r0, r1, r6, UInt64.reduceToNat] at k
      exact absurd ⟨by omega, by omega, by omega⟩ B
    · exact absurd h (by decide)
  obtain ⟨b0, b1, b2⟩ := B
  have wk : (big x * 2097152).toNat = p.pages * (2 * MiB) := by rw [mu _ _ (by rw [r6]; simp; omega), r6]; rfl
  have F : ∀ (a n b k : UInt64) (a' n' b' k' : Nat), a.toNat = a' → n.toNat = n' → b.toNat = b' → k.toNat = k' → a' < 2 ^ 51 → b' < 2 ^ 51 → n' < 2 ^ 40 → k' < 2 ^ 40 → (far a n b k == 1) = decide (Apart a' n' b' k') := by
    intro a n b k a' n' b' k' e1 e2 e3 e4 h1 h2 h3 h4; subst e1 e2 e3 e4; exact far_iff a n b k (by omega) (by omega)
  have s2 : p.pages * (2 * MiB) < 2 ^ 40 := by omega
  have m2 : (2097152 : UInt64).toNat = 2 * MiB := rfl
  have m16 : (16777216 : UInt64).toNat = 16 * MiB := rfl
  have w2 : 2 * MiB < 2 ^ 40 := by decide
  have w16 : 16 * MiB < 2 ^ 40 := by decide
  have one : ∀ (n : Nat) (i j : UInt64), j < i → (alone (n + 1) x i j == 1) = (far (at' x i) (size x i) (at' x j) (size x j) == 1 && alone n x i (j + 1) == 1) := by
    intro n i j h; rw [alone, if_pos h]; cases k : far (at' x i) (size x i) (at' x j) (size x j) == 1 <;> simp
  have stop : ∀ (n : Nat) (i : UInt64), (alone n x i i == 1) = true := by intro n i; cases n <;> simp [alone]
  have z0 : size x 0 = 16384 := rfl
  have z1 : size x 1 = 2097152 := rfl
  have z2 : size x 2 = 2097152 := rfl
  have z3 : size x 3 = 2097152 := rfl
  have z4 : size x 4 = 16777216 := rfl
  have z5 : size x 5 = big x * 2097152 := rfl
  have c2 : (alone 5 x 2 0 == 1) = decide (Apart p.code (2 * MiB) p.tables 16384 ∧ Apart p.code (2 * MiB) p.boss (2 * MiB)) := by
    rw [one 4 2 0 (by decide), one 3 2 (0 + 1) (by decide), show (0 + 1 + 1 : UInt64) = 2 from rfl, stop, show (0 + 1 : UInt64) = 1 from rfl, z0, z1, z2,
      F _ _ _ _ _ _ _ _ r2 m2 r0 rfl l2 b0 w2 (by decide), F _ _ _ _ _ _ _ _ r2 m2 r1 m2 l2 l1 w2 w2]; simp
  have c3 : (alone 5 x 3 0 == 1) = decide (Apart p.input (2 * MiB) p.tables 16384 ∧ Apart p.input (2 * MiB) p.boss (2 * MiB) ∧ Apart p.input (2 * MiB) p.code (2 * MiB)) := by
    rw [one 4 3 0 (by decide), one 3 3 (0 + 1) (by decide), one 2 3 (0 + 1 + 1) (by decide), show (0 + 1 + 1 + 1 : UInt64) = 3 from rfl, stop, show (0 + 1 + 1 : UInt64) = 2 from rfl, show (0 + 1 : UInt64) = 1 from rfl, z0, z1, z2, z3,
      F _ _ _ _ _ _ _ _ r3 m2 r0 rfl l3 b0 w2 (by decide), F _ _ _ _ _ _ _ _ r3 m2 r1 m2 l3 l1 w2 w2, F _ _ _ _ _ _ _ _ r3 m2 r2 m2 l3 l2 w2 w2]; simp
  have c4 : (alone 5 x 4 0 == 1) = decide (Apart p.output (16 * MiB) p.tables 16384 ∧ Apart p.output (16 * MiB) p.boss (2 * MiB) ∧ Apart p.output (16 * MiB) p.code (2 * MiB) ∧ Apart p.output (16 * MiB) p.input (2 * MiB)) := by
    rw [one 4 4 0 (by decide), one 3 4 (0 + 1) (by decide), one 2 4 (0 + 1 + 1) (by decide), one 1 4 (0 + 1 + 1 + 1) (by decide), show (0 + 1 + 1 + 1 + 1 : UInt64) = 4 from rfl, stop, show (0 + 1 + 1 + 1 : UInt64) = 3 from rfl, show (0 + 1 + 1 : UInt64) = 2 from rfl, show (0 + 1 : UInt64) = 1 from rfl, z0, z1, z2, z3, z4,
      F _ _ _ _ _ _ _ _ r4 m16 r0 rfl l4 b0 w16 (by decide), F _ _ _ _ _ _ _ _ r4 m16 r1 m2 l4 l1 w16 w2, F _ _ _ _ _ _ _ _ r4 m16 r2 m2 l4 l2 w16 w2, F _ _ _ _ _ _ _ _ r4 m16 r3 m2 l4 l3 w16 w2]; simp
  have c5 : (alone 5 x 5 0 == 1) = decide (Apart p.work (p.pages * (2 * MiB)) p.tables 16384 ∧ Apart p.work (p.pages * (2 * MiB)) p.boss (2 * MiB) ∧ Apart p.work (p.pages * (2 * MiB)) p.code (2 * MiB) ∧ Apart p.work (p.pages * (2 * MiB)) p.input (2 * MiB) ∧ Apart p.work (p.pages * (2 * MiB)) p.output (16 * MiB)) := by
    rw [one 4 5 0 (by decide), one 3 5 (0 + 1) (by decide), one 2 5 (0 + 1 + 1) (by decide), one 1 5 (0 + 1 + 1 + 1) (by decide), one 0 5 (0 + 1 + 1 + 1 + 1) (by decide), show (0 + 1 + 1 + 1 + 1 + 1 : UInt64) = 5 from rfl, stop, show (0 + 1 + 1 + 1 + 1 : UInt64) = 4 from rfl, show (0 + 1 + 1 + 1 : UInt64) = 3 from rfl, show (0 + 1 + 1 : UInt64) = 2 from rfl, show (0 + 1 : UInt64) = 1 from rfl, z0, z1, z2, z3, z4, z5,
      F _ _ _ _ _ _ _ _ r5 wk r0 rfl l5 b0 s2 (by decide), F _ _ _ _ _ _ _ _ r5 wk r1 m2 l5 l1 s2 w2, F _ _ _ _ _ _ _ _ r5 wk r2 m2 l5 l2 s2 w2, F _ _ _ _ _ _ _ _ r5 wk r3 m2 l5 l3 s2 w2, F _ _ _ _ _ _ _ _ r5 wk r4 m16 l5 l4 s2 w16]; simp
  have k0 : at' x 0 < 2251799813685248 := (lt' _ _).2 (by rw [r0]; exact b0)
  have k1 : at' x 1 < 2147483648 := (lt' _ _).2 (by rw [r1]; exact b1)
  have k2 : big x ≤ 448 := UInt64.le_iff_toNat_le.2 (by rw [r6]; exact b2)
  simp only [k0, k1, k2, c2, c3, c4, c5, decide_true, Bool.true_and, ← Bool.decide_and, decide_eq_true_eq, true_and]
  constructor
  · intro h; split at h
    · rename_i q; exact ⟨⟨a0, a1, a2, a3, a4, a5⟩, ⟨b0, b1, l2, l3, l4, l5, b2⟩, q.1.1.1, q.1.1.2, q.1.2, q.2⟩
    · exact absurd h (by decide)
  · intro g; rw [if_pos ⟨⟨⟨g.code, g.input⟩, g.output⟩, g.work⟩]; rfl

/-! ## The program: the tables -/
/-- entry i of the four tables -/
def ent (p : Places) (i : Nat) : Nat :=
  if i < 512 then (if i = 0 then p.tables + 4096 + 7 else 0)
  else if i < 1024 then (if i - 512 = 2 then p.tables + 8192 + 7 else if i - 512 = p.boss / 1073741824 then p.tables + 12288 + 3 else 0)
  else if i < 1536 then
    (if i - 1024 = 0 then p.code + 133 else if i - 1024 = 8 then p.input + 9223372036854775941 else if 16 ≤ i - 1024 ∧ i - 1024 < 24 then p.output + (i - 1024 - 16) * 2097152 + 9223372036854775943
     else if 64 ≤ i - 1024 ∧ i - 1024 < 64 + p.pages then p.work + (i - 1024 - 64) * 2097152 + 9223372036854775943 else 0)
  else if i - 1536 = p.boss / 2097152 % 512 then p.boss + 131 else 0
theorem plus {a b : UInt64} {n k : Nat} (h1 : a.toNat = n) (h2 : b.toNat = k) (h : n + k < 2 ^ 64) : (a + b).toNat = n + k := by rw [ad _ _ (by rw [h1, h2]; exact h), h1, h2]
theorem less {a b : UInt64} {n k : Nat} (h1 : a.toNat = n) (h2 : b.toNat = k) (h : k ≤ n) : (a - b).toNat = n - k := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), h1, h2]
theorem same {a b : UInt64} {n k : Nat} (h1 : a.toNat = n) (h2 : b.toNat = k) : (a == b) = true ↔ n = k := by rw [eq', h1, h2, decide_eq_true_iff]
/-- the four kinds of entry, with j counted from the beginning of a table -/
theorem user_nat (p : Places) (x : List UInt8) (r : Reads p x) (g : p.Good) (j : UInt64) (J : Nat) (e : j.toNat = J) (hJ : J < 512) :
    (user x j).toNat = if J = 0 then p.code + 133 else if J = 8 then p.input + 9223372036854775941 else if 16 ≤ J ∧ J < 24 then p.output + (J - 16) * 2097152 + 9223372036854775943
      else if 64 ≤ J ∧ J < 64 + p.pages then p.work + (J - 64) * 2097152 + 9223372036854775943 else 0 := by
  obtain ⟨-, -, r2, r3, r4, r5, r6⟩ := r
  obtain ⟨-, -, b2, b3, b4, b5, b6⟩ := g.low
  have c0 : (j == 0) = true ↔ J = 0 := same e rfl
  have c1 : (j == 8) = true ↔ J = 8 := same e rfl
  have c2 : (16 <= j && j < 24) = true ↔ 16 ≤ J ∧ J < 24 := by rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, UInt64.le_iff_toNat_le, lt', e]; exact Iff.rfl
  have w : (64 + big x).toNat = 64 + p.pages := plus rfl r6 (by omega)
  have c3 : (64 <= j && j < 64 + big x) = true ↔ 64 ≤ J ∧ J < 64 + p.pages := by rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, UInt64.le_iff_toNat_le, lt', e, w]; exact Iff.rfl
  have area : ∀ (a s : UInt64) (A q : Nat), a.toNat = A → A < 2 ^ 51 → s.toNat = q → q ≤ J → (a + (j - s) * 2097152 + 9223372036854775943).toNat = A + (J - q) * 2097152 + 9223372036854775943 := by
    intro a s A q h1 h2 h3 h4
    have e1 : (j - s).toNat = J - q := less e h3 h4
    have e2 : ((j - s) * 2097152).toNat = (J - q) * 2097152 := by rw [UInt64.toNat_mul, e1]; exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)
    exact plus (plus h1 e2 (by omega)) (by decide) (by omega)
  unfold user
  by_cases k0 : J = 0
  · rw [if_pos (c0.2 k0), if_pos k0]; exact plus r2 (by decide) (by omega)
  rw [if_neg (fun q => k0 (c0.1 q)), if_neg k0]
  by_cases k1 : J = 8
  · rw [if_pos (c1.2 k1), if_pos k1]; exact plus r3 (by decide) (by omega)
  rw [if_neg (fun q => k1 (c1.1 q)), if_neg k1]
  by_cases k2 : 16 ≤ J ∧ J < 24
  · rw [if_pos (c2.2 k2), if_pos k2]; exact area _ 16 _ 16 r4 b4 (by decide) k2.1
  rw [if_neg (fun q => k2 (c2.1 q)), if_neg k2]
  by_cases k3 : 64 ≤ J ∧ J < 64 + p.pages
  · rw [if_pos (c3.2 k3), if_pos k3]; exact area _ 64 _ 64 r5 b5 (by decide) k3.1
  rw [if_neg (fun q => k3 (c3.1 q)), if_neg k3]; decide
theorem tops_nat (p : Places) (x : List UInt8) (r : Reads p x) (g : p.Good) (j : UInt64) (J : Nat) (e : j.toNat = J) :
    (pml4 x j).toNat = (if J = 0 then p.tables + 4096 + 7 else 0) ∧ (pdpt x j).toNat = (if J = 2 then p.tables + 8192 + 7 else if J = p.boss / 1073741824 then p.tables + 12288 + 3 else 0) ∧
    (boss x j).toNat = if J = p.boss / 2097152 % 512 then p.boss + 131 else 0 := by
  obtain ⟨r0, r1, -⟩ := r
  obtain ⟨b0, b1, -⟩ := g.low
  have c0 : (j == 0) = true ↔ J = 0 := same e rfl
  have c1 : (j == 2) = true ↔ J = 2 := same e rfl
  have c2 : (j == at' x 1 / 1073741824) = true ↔ J = p.boss / 1073741824 := same e (by rw [UInt64.toNat_div, r1]; simp only [UInt64.reduceToNat])
  have c3 : (j == at' x 1 / 2097152 % 512) = true ↔ J = p.boss / 2097152 % 512 := same e (by rw [UInt64.toNat_mod, UInt64.toNat_div, r1]; simp only [UInt64.reduceToNat])
  refine ⟨?_, ?_, ?_⟩
  · unfold pml4; by_cases k : J = 0
    · rw [if_pos (c0.2 k), if_pos k]; exact plus (plus r0 (by decide) (by omega)) (by decide) (by omega)
    · rw [if_neg (fun q => k (c0.1 q)), if_neg k]; decide
  · unfold pdpt; by_cases k : J = 2
    · rw [if_pos (c1.2 k), if_pos k]; exact plus (plus r0 (by decide) (by omega)) (by decide) (by omega)
    · rw [if_neg (fun q => k (c1.1 q)), if_neg k]; by_cases k' : J = p.boss / 1073741824
      · rw [if_pos (c2.2 k'), if_pos k']; exact plus (plus r0 (by decide) (by omega)) (by decide) (by omega)
      · rw [if_neg (fun q => k' (c2.1 q)), if_neg k']; decide
  · unfold boss; by_cases k : J = p.boss / 2097152 % 512
    · rw [if_pos (c3.2 k), if_pos k]; exact plus r1 (by decide) (by omega)
    · rw [if_neg (fun q => k (c3.1 q)), if_neg k]; decide
theorem entry_nat (p : Places) (x : List UInt8) (r : Reads p x) (g : p.Good) (i : UInt64) (hi : i.toNat < 2048) : (entry x i).toNat = ent p i.toNat := by
  have T := tops_nat p x r g
  unfold entry ent
  by_cases c1 : i.toNat < 512
  · rw [if_pos ((lt' _ _).2 c1), if_pos c1]; exact (T i _ rfl).1
  rw [if_neg (fun k => c1 ((lt' _ _).1 k)), if_neg c1]
  by_cases c2 : i.toNat < 1024
  · rw [if_pos ((lt' _ _).2 c2), if_pos c2]; exact (T _ _ (less rfl (by decide) (by omega))).2.1
  rw [if_neg (fun k => c2 ((lt' _ _).1 k)), if_neg c2]
  by_cases c3 : i.toNat < 1536
  · rw [if_pos ((lt' _ _).2 c3), if_pos c3]; exact user_nat p x r g _ _ (less rfl (by decide) (by omega)) (by omega)
  rw [if_neg (fun k => c3 ((lt' _ _).1 k)), if_neg c3]; exact (T _ _ (less rfl (by decide) (by omega))).2.2
def le8 (a : Nat) : List UInt8 := [.ofNat a, .ofNat (a / 2 ^ 8), .ofNat (a / 2 ^ 16), .ofNat (a / 2 ^ 24), .ofNat (a / 2 ^ 32), .ofNat (a / 2 ^ 40), .ofNat (a / 2 ^ 48), .ofNat (a / 2 ^ 56)]
theorem p8_eq (x o : List UInt8) (a : UInt64) : p8 x o a = o ++ le8 a.toNat := by
  have k : ∀ s : UInt64, s.toNat < 64 → (a >>> s).toUInt8 = UInt8.ofNat (a.toNat / 2 ^ s.toNat) := fun s hs => by
    apply UInt8.toNat_inj.1; rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']
  have k0 : a.toUInt8 = UInt8.ofNat a.toNat := by apply UInt8.toNat_inj.1; simp
  simp only [p8, put, le8, List.append_assoc, List.cons_append, List.nil_append, k0]
  rw [k 56 (by decide), k 48 (by decide), k 40 (by decide), k 32 (by decide), k 24 (by decide), k 16 (by decide), k 8 (by decide)]; rfl
theorem go_eq (p : Places) (x : List UInt8) (r : Reads p x) (g : p.Good) (n : Nat) : ∀ (i : UInt64) (o : List UInt8), i.toNat + n = 2048 → go n x i o = o ++ (List.range n).flatMap fun j => le8 (ent p (i.toNat + j)) := by
  induction n with
  | zero => intro i o _; simp [go]
  | succ n ih =>
    intro i o h
    have e : (i + 1).toNat = i.toNat + 1 := by rw [ad _ _ (by simp; omega)]; rfl
    rw [go, ih _ _ (by omega), p8_eq, entry_nat p x r g i (by omega), e, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    simp only [Nat.add_zero, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]
/-- the program writes the four tables, or nothing if the places are not good -/
theorem tables_eq (p : Places) (h : p.Small) : (p.Good → m p.write = (List.range 2048).flatMap fun i => le8 (ent p i)) ∧ (¬ p.Good → m p.write = []) := by
  have r := reads p h; have i := good_iff p _ r
  refine ⟨fun g => ?_, fun g => by rw [m, if_neg (fun k => g (i.1 k))]⟩
  have e : ∀ n, n = 2048 → go n p.write 0 [] = (List.range n).flatMap fun i => le8 (ent p i) := by
    intro n hn; rw [go_eq p _ r g n 0 [] (by rw [hn]; decide), show (0 : UInt64).toNat = 0 from rfl]; simp only [Nat.zero_add, List.nil_append]
  rw [m, if_pos (i.2 g), e 2048 (Eq.refl _)]

/-! ## The walk over them -/
/-- the tables lie at their place in memory -/
def Loaded (p : Places) (mem : Nat → UInt8) : Prop := ∀ k < 16384, mem (p.tables + k) = (m p.write).getD k 0
theorem ent_lt (p : Places) (g : p.Good) (i : Nat) (hi : i < 2048) : ent p i < 2 ^ 64 := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := g.low
  unfold ent; repeat' split
  all_goals omega
theorem word_eq (p : Places) (h : p.Small) (g : p.Good) (mem : Nat → UInt8) (hm : Loaded p mem) (i : Nat) (hi : i < 2048) : word mem (p.tables + i * 8) = ent p i := by
  have b := (blocks 8 (fun i => le8 (ent p i)) 2048 (fun _ => rfl)).2
  have e : ∀ j < 8, mem (p.tables + i * 8 + j) = (le8 (ent p i)).getD j 0 := fun j hj => by
    rw [Nat.add_assoc, hm _ (by omega), (tables_eq p h).1 g]; exact b i j hi hj
  have l := ent_lt p g i hi
  generalize ent p i = a at *
  simp only [word, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldr_cons, List.foldr_nil, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide),
    le8, List.getD_cons_zero, List.getD_cons_succ, UInt8.toNat_ofNat']
  omega
section
variable (mem : Nat → UInt8) (va : Nat)
theorem walk_absent (l t : Nat) (r : Page) (h : word mem (t + va / 2 ^ (12 + 9 * l) % 512 * 8) = 0) : walk mem (l + 1) t va r = none := by
  rw [walk, h]; rfl
/-- an entry that leads to the next table -/
theorem walk_table (l t A : Nat) (hl : l ≠ 0) (r : Page) (u : Bool) (h : word mem (t + va / 2 ^ (12 + 9 * l) % 512 * 8) = A + if u then 7 else 3) (h1 : A % 4096 = 0) (h2 : A < 2 ^ 52) :
    walk mem (l + 1) t va r = walk mem l A va ⟨0, r.user && u, r.write, r.exec⟩ := by
  have b7 : bit 7 (A + if u then 7 else 3) = false := by cases u <;> simp [bit] <;> omega
  have b0 : bit 0 (A + if u then 7 else 3) = true := by cases u <;> simp [bit] <;> omega
  have b1 : bit 1 (A + if u then 7 else 3) = true := by cases u <;> simp [bit] <;> omega
  have b2 : bit 2 (A + if u then 7 else 3) = u := by cases u <;> simp [bit] <;> omega
  have b63 : bit 63 (A + if u then 7 else 3) = false := by cases u <;> simp [bit] <;> omega
  have a : (A + if u then 7 else 3) % 2 ^ 52 / 4096 * 4096 = A := by cases u <;> simp <;> omega
  rw [walk]; dsimp only; rw [h, b7, b0, b1, b2, b63, a]; simp [hl]
theorem parts {e A : Nat} (K a b c d : Nat) (h : e = A + K) (k : K = a + b + c + d) : e = A + a + b + c + d := by rw [h, k]; simp only [Nat.add_assoc]
/-- an entry that is a page of 2 MiB -/
theorem walk_page (t A : Nat) (r : Page) (u w n : Bool) (h : word mem (t + va / 2 ^ 21 % 512 * 8) = A + 129 + (if u then 4 else 0) + (if w then 2 else 0) + if n then 2 ^ 63 else 0) (h1 : A % 2 ^ 21 = 0) (h2 : A < 2 ^ 52) :
    walk mem 2 t va r = some ⟨A + va % 2 ^ 21, r.user && u, r.write && w, r.exec && !n⟩ := by
  generalize he : A + 129 + (if u then 4 else 0) + (if w then 2 else 0) + (if n then 2 ^ 63 else 0) = e at h
  have b7 : bit 7 e = true := by cases u <;> cases w <;> cases n <;> simp at he <;> simp [bit] <;> omega
  have b0 : bit 0 e = true := by cases u <;> cases w <;> cases n <;> simp at he <;> simp [bit] <;> omega
  have b1 : bit 1 e = w := by cases u <;> cases w <;> cases n <;> simp at he <;> simp [bit] <;> omega
  have b2 : bit 2 e = u := by cases u <;> cases w <;> cases n <;> simp at he <;> simp [bit] <;> omega
  have b63 : bit 63 e = n := by cases u <;> cases w <;> cases n <;> simp at he <;> simp [bit] <;> omega
  have a : e % 2 ^ 52 / 2 ^ 21 * 2 ^ 21 = A := by cases u <;> cases w <;> cases n <;> simp at he <;> omega
  have q : e / 2 ^ 13 % 2 ^ 8 = 0 := by cases u <;> cases w <;> cases n <;> simp at he <;> omega
  rw [walk]; dsimp only; rw [show 12 + 9 * 1 = 21 from rfl, h, b7, b0, b1, b2, b63, a, show 9 * 1 - 1 = 8 from rfl, q]; simp
end
/-- **The tables allow exactly what the box should allow, for every 64-bit address:** the four areas with their rights at their places, the supervisor's page for the supervisor, and nothing else. -/
theorem box_tables (p : Places) (h : p.Small) (g : p.Good) (mem : Nat → UInt8) (hm : Loaded p mem) (va : Nat) (hv : va < 2 ^ 64) : translate mem p.tables va = allowed p va := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := g.low
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := g.aligned
  simp only [Nat.reduceMul] at a1 a2 a3 a4 a5
  have W := word_eq p h g mem hm
  have nothing : 2 ^ 32 ≤ va → allowed p va = none := fun k => by
    unfold allowed
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  unfold translate
  by_cases can : va < 2 ^ 47 ∨ 2 ^ 64 - 2 ^ 47 ≤ va ∧ va < 2 ^ 64
  case neg => rw [if_neg can, nothing (by omega)]
  rw [if_pos can]
  by_cases i4 : va / 2 ^ 39 % 512 = 0
  case neg =>
    rw [nothing (by omega)]
    refine walk_absent mem va 3 _ _ ?_
    rw [show 12 + 9 * 3 = 39 from rfl, W _ (by omega), ent, if_pos (by omega), if_neg i4]
  have v39 : va < 2 ^ 39 := by omega
  rw [walk_table mem va 3 _ (p.tables + 4096) (by decide) _ true (by rw [show 12 + 9 * 3 = 39 from rfl, W _ (by omega), ent, if_pos (by omega), if_pos i4]; simp) (by omega) (by omega)]
  have W3 : word mem (p.tables + 4096 + va / 2 ^ (12 + 9 * 2) % 512 * 8) = ent p (512 + va / 2 ^ 30) := by
    rw [show p.tables + 4096 + va / 2 ^ (12 + 9 * 2) % 512 * 8 = p.tables + (512 + va / 2 ^ 30) * 8 by simp only [Nat.reduceMul, Nat.reduceAdd]; omega, W _ (by omega)]
  by_cases c2 : va / 2 ^ 30 = 2
  · rw [walk_table mem va 2 _ (p.tables + 8192) (by decide) _ true (by rw [W3, c2, ent, if_neg (by omega), if_pos (by omega), if_pos (by omega)]; simp) (by omega) (by omega)]
    have s : va / 2 ^ 21 % 512 = (va - 0x80000000) / 2 ^ 21 := by omega
    have W2 : word mem (p.tables + 8192 + va / 2 ^ 21 % 512 * 8) = ent p (1024 + (va - 0x80000000) / 2 ^ 21) := by
      rw [show p.tables + 8192 + va / 2 ^ 21 % 512 * 8 = p.tables + (1024 + (va - 0x80000000) / 2 ^ 21) * 8 by omega, W _ (by omega)]
    unfold ent at W2; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at W2
    unfold allowed
    by_cases k0 : (va - 0x80000000) / 2 ^ 21 = 0
    · rw [if_pos (by omega)] at W2
      rw [walk_page mem va _ p.code _ true false false (parts _ _ _ _ _ W2 (by decide)) (by omega) (by omega), if_pos (by omega)]; simp; omega
    rw [if_neg (by omega)] at W2; rw [if_neg (by omega)]
    by_cases k1 : (va - 0x80000000) / 2 ^ 21 = 8
    · rw [if_pos (by omega)] at W2
      rw [walk_page mem va _ p.input _ true false true (parts _ _ _ _ _ W2 (by decide)) (by omega) (by omega), if_pos (by omega)]; simp; omega
    rw [if_neg (by omega)] at W2; rw [if_neg (by omega)]
    by_cases k2 : 16 ≤ (va - 0x80000000) / 2 ^ 21 ∧ (va - 0x80000000) / 2 ^ 21 < 24
    · rw [if_pos (by omega)] at W2
      rw [walk_page mem va _ (p.output + (1024 + (va - 0x80000000) / 2 ^ 21 - 1024 - 16) * 2097152) _ true true true (parts _ _ _ _ _ W2 (by decide)) (by omega) (by omega), if_pos (by omega)]; simp; omega
    rw [if_neg (by omega)] at W2; rw [if_neg (by omega)]
    by_cases k3 : 64 ≤ (va - 0x80000000) / 2 ^ 21 ∧ (va - 0x80000000) / 2 ^ 21 < 64 + p.pages
    · rw [if_pos (by omega)] at W2
      rw [walk_page mem va _ (p.work + (1024 + (va - 0x80000000) / 2 ^ 21 - 1024 - 64) * 2097152) _ true true true (parts _ _ _ _ _ W2 (by decide)) (by omega) (by omega), if_pos (by omega)]; simp; omega
    rw [if_neg (by omega)] at W2
    rw [walk_absent mem va 1 _ _ W2, if_neg (by omega), if_neg (by omega)]
  · by_cases c1 : va / 2 ^ 30 = p.boss / 2 ^ 30
    · rw [walk_table mem va 2 _ (p.tables + 12288) (by decide) _ false (by rw [W3, c1, ent, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]; simp) (by omega) (by omega)]
      have W2 : word mem (p.tables + 12288 + va / 2 ^ 21 % 512 * 8) = ent p (1536 + va / 2 ^ 21 % 512) := by
        rw [show p.tables + 12288 + va / 2 ^ 21 % 512 * 8 = p.tables + (1536 + va / 2 ^ 21 % 512) * 8 by omega, W _ (by omega)]
      unfold ent at W2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at W2
      unfold allowed
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      by_cases k : va / 2 ^ 21 % 512 = p.boss / 2 ^ 21 % 512
      · rw [if_pos (by omega)] at W2
        rw [walk_page mem va _ p.boss _ false true false (parts _ _ _ _ _ W2 (by decide)) (by omega) (by omega), if_pos (by omega)]; simp; omega
      · rw [if_neg (by omega)] at W2; rw [walk_absent mem va 1 _ _ W2, if_neg (by omega)]
    · rw [walk_absent mem va 2 _ _ (by rw [W3, ent, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)])]
      unfold allowed
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
/-- The program gives 16 KiB of tables if the places are good, else nothing: so whoever loads what it gives has `p.Good`, no area of ring 3 in the tables, the supervisor's page or another area. -/
theorem box_checked (p : Places) (h : p.Small) : ((m p.write).length = 16384 ↔ p.Good) ∧ (m p.write = [] ↔ ¬ p.Good) := by
  obtain ⟨t1, t2⟩ := tables_eq p h
  by_cases g : p.Good
  · have l : (m p.write).length = 16384 := by rw [t1 g]; exact (blocks 8 (fun i => le8 (ent p i)) 2048 (fun _ => rfl)).1
    exact ⟨⟨fun _ => g, fun _ => l⟩, ⟨fun e => by rw [e] at l; exact absurd l (by decide), fun k => absurd g k⟩⟩
  · rw [t2 g]; exact ⟨⟨fun k => absurd k (by decide), fun k => absurd k g⟩, ⟨fun _ => g, fun _ => rfl⟩⟩
