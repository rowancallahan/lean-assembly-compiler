-- uses: Text Opts Num Skip
/-- `+N`: true and N. `-N` is `N` -/
def signed : List UInt8 → Bool × Option Nat
  | 43 :: a => (true, number a)
  | 45 :: a => (false, number a)
  | a => (false, number a)
/-- how many of `total` lines or bytes to leave out: from number `n` on (`+n`), or all but the last `n` -/
def leaveOut (plus : Bool) (n total : Nat) : Nat := if plus then n - 1 else total - n
/-- the output for the number `a`, if it is one -/
def tailOf (bytes : Bool) (a : Bool × Option Nat) (inp : List UInt8) : UInt8 × List UInt8 :=
  match a with
  | (_, none) => (1, [])
  | (plus, some n) => (0, if bytes then inp.drop (leaveOut plus n inp.length) else dropLines (leaveOut plus n (lines inp).length) inp)
/-- 110 is `n`, 99 is `c` -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [] [110, 99] [] args with
  | some (l, []) => match valueOf 110 l, valueOf 99 l with
    | none, none => tailOf false (false, some 10) inp
    | some a, none => tailOf false (signed a) inp
    | none, some a => tailOf true (signed a) inp
    | some _, some _ => (1, [])
  | _ => (1, [])
theorem lineCount_eq (k : Nat) : ∀ (l : List UInt8), l.length ≤ k → ∀ (n : Nat) (x : List UInt8) (i e a : UInt64), Seg x i e l → l.length ≤ n → a.toNat + l.length < 2 ^ 32 → (lineCount n x i e a).toNat = a.toNat + (lines l).length ∧ (lines l).length ≤ l.length := by
  induction k with
  | zero =>
    intro l hl n x i e a h _ _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases n <;> simp [lineCount, h.nil, lines_nil]
  | succ k ih =>
    intro l hl n x i e a h hn ha
    by_cases h0 : l = []
    · subst h0; cases n <;> simp [lineCount, h.nil, lines_nil]
    · obtain ⟨c, b, h1, _, h3, h4, h5, _⟩ := line_step h h0
      cases n with
      | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) h0
      | succ n =>
        have hlt : i < e := by
          cases l with
          | nil => exact absurd rfl h0
          | cons b l => exact h.cons.1
        have e1 : (a + 1).toNat = a.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        obtain ⟨g1, g2⟩ := ih b (by omega) n x _ e (a + 1) h5 (by omega) (by omega)
        rw [lineCount, if_pos hlt, g1, h1, e1, List.length_cons]; omega
theorem sign_num {x p j a} (ha : 0 ∉ a) (h : Seg x p j a) (h0 : rd x j = 0) :
    (if rd x p == 43 then 1 else 0 : UInt64) = (if (signed a).1 then 1 else 0) ∧
    (1099511627776 < num x (if (if rd x p == 43 then 1 else 0 : UInt64) == 1 || rd x p == 45 then p + 1 else p) ↔ (signed a).2 = none) ∧
    (num x (if (if rd x p == 43 then 1 else 0 : UInt64) == 1 || rd x p == 45 then p + 1 else p)).toNat = (signed a).2.getD 2199023255552 := by
  cases a with
  | nil => cases h.nil_eq; simp [h0, signed]; exact ⟨num_none (by simp) h h0, num_eq (by simp) h h0⟩
  | cons b a =>
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    have ha' : 0 ∉ a := by simp at ha; exact ha.2
    by_cases b1 : b = 43
    · subst b1; simp [h2, signed]; exact ⟨num_none ha' h3 h0, num_eq ha' h3 h0⟩
    · by_cases b2 : b = 45
      · subst b2; simp [h2, signed]; exact ⟨num_none ha' h3 h0, num_eq ha' h3 h0⟩
      · have hs : signed (b :: a) = (false, number (b :: a)) := by unfold signed; split <;> simp_all
        simp [h2, eqn, b1, b2, hs]; exact ⟨num_none ha h h0, num_eq ha h h0⟩
theorem amount (s : Bool) (k t : UInt64) (n T : Nat) (hk : k.toNat = n) (ht : t.toNat = T) :
    (if (if s then 1 else 0 : UInt64) == 1 then (if k == 0 then 0 else k - 1) else if k < t then t - k else 0).toNat = leaveOut s n T := by
  subst hk ht; cases s
  · simp only [Bool.false_eq_true, if_false, leaveOut, show ((0 : UInt64) == 1) = false from rfl, lt64]
    split
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]
    · simp; omega
  · simp only [if_true, leaveOut, beq_self_eq_true]
    by_cases hk : k = 0
    · subst hk; rfl
    · rw [if_neg (by simpa using hk), (pred_nat k hk).1]
theorem rest_eq {x e inp} (hi : Seg x e (len x) inp) (b s : Bool) (k : UInt64) (n : Nat) (hk : k.toNat = n) :
    rest x (if b then 1 else 0) e (if s then 1 else 0) k = (tailOf b (s, some n) inp).1 :: (tailOf b (s, some n) inp).2 := by
  have lns := fun k => copy_all (skipLines_eq inp _ x _ _ k hi hi.fuel).2 (put [] 0)
  have byt := fun k => copy_all (skipBytes_eq k hi).2 (put [] 0)
  have cnt := (lineCount_eq _ inp (Nat.le_refl _) (len' x) x _ _ 0 hi hi.fuel (by have := hi.le; simp; omega)).1
  simp only [UInt64.toNat_zero, Nat.zero_add] at cnt
  cases b
  · have := amount s k _ n _ hk cnt
    simp only [rest, Bool.false_eq_true, if_false, beq_self_eq_true, if_true, lns, this]; rfl
  · have := amount s k _ n _ hk hi.size
    simp only [rest, if_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, if_false, byt, this]; rfl
theorem signedRest_eq {x e inp p j a} (hi : Seg x e (len x) inp) (b : Bool) (ha : 0 ∉ a) (h : Seg x p j a) (h0 : rd x j = 0) :
    signedRest x (if b then 1 else 0) e p = (tailOf b (signed a) inp).1 :: (tailOf b (signed a) inp).2 := by
  obtain ⟨q0, q1, q2⟩ := sign_num ha h h0
  rw [signedRest]
  rcases hs : signed a with ⟨s, _ | n⟩
  · rw [hs] at q1; simp only [q1.2 rfl, if_true]; rfl
  · rw [hs] at q0 q1 q2; simp only [reduceCtorEq, iff_false] at q1
    simp only [if_neg q1]; rw [q0] at q2 ⊢; exact rest_eq hi b s _ n q2
theorem tail_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have hn := opt_eq (f := 0) (w := 0x6e63) (F := []) (W := [110, 99]) h (packed _ _ (by decide)) (packed _ _ (by decide)) 110
  have hc := opt_eq (f := 0) (w := 0x6e63) (F := []) (W := [110, 99]) h (packed _ _ (by decide)) (packed _ _ (by decide)) 99
  have hi := stdin_at hf h
  have hb := (block_at h).1
  generalize block args fs inp = x at *
  have h1 := hn.bad hb (by decide)
  rw [m, spec]
  simp only [show UInt8.toUInt64 110 = 110 from rfl, show UInt8.toUInt64 99 = 99 from rfl] at *
  match ho : options [] [110, 99] [] args with
  | none => rw [ho] at h1; rw [if_pos (by simp [show ¬ (optOf x 0 0x6e63 110).ops = argsEnd x from fun q => by simpa using h1.1 q])]; rfl
  | some (l, o :: ops) => rw [ho] at h1; rw [if_pos (by simp [show ¬ (optOf x 0 0x6e63 110).ops = argsEnd x from fun q => by simpa using h1.1 q])]; rfl
  | some (l, []) =>
    rw [ho] at hn hc h1
    have h1 := h1.2 ⟨l, rfl⟩
    have g1 := hn.given; have g2 := hc.given
    simp only [h1]
    cases v1 : valueOf 110 l with
    | none =>
      cases v2 : valueOf 99 l with
      | none => simp only [g1.2 v1, g2.2 v2, bne_self_eq_false, Bool.false_and, Bool.or_self, Bool.false_eq_true, if_false]; exact rest_eq hi false false 10 10 rfl
      | some a =>
        obtain ⟨z2, z3, j, z4, z5⟩ := hc.value v2 (by simp)
        simp only [g1.2 v1, bne_self_eq_false, Bool.false_and, Bool.or_self, Bool.false_eq_true, if_false, if_pos (bne_iff_ne.2 z2)]
        exact signedRest_eq hi true z3 z4 z5
    | some a =>
      obtain ⟨z2, z3, j, z4, z5⟩ := hn.value v1 (by simp)
      cases v2 : valueOf 99 l with
      | some a => simp [z2, (hc.value v2 (by simp)).1]; rfl
      | none =>
        simp only [g2.2 v2, bne_self_eq_false, Bool.and_false, Bool.or_self, Bool.false_eq_true, if_false, if_pos (bne_iff_ne.2 z2)]
        exact signedRest_eq hi false z3 z4 z5
