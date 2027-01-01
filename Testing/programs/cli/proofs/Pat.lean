-- uses: Fits Cell
/-! The proofs of lib/Pat.lean: the numbers in the buffer are a pattern with marks, and `pass` does what `St.pass` does. -/
/-- five numbers are the set `s` -/
def IsSet (s : UInt8 → Bool) (l : List UInt64) : Prop :=
  (∃ c : UInt8, l = [0, 0, 0, c.toUInt64, 0] ∧ s = (· == c)) ∨ ∃ w, w.length = 4 ∧ l = w ++ [1] ∧ ∀ c : UInt8, bitOf c.toUInt64 (w.getD (c.toNat / 64) 0) = if s c then 1 else 0
/-- a place between the bytes `a` and `b` as a number -/
def wordy (c : Option UInt8) : Bool := match c with | some c => wordByte c.toUInt64 == 1 | none => false
def bits (a b : Option UInt8) : UInt64 :=
  (if a.isNone then 1 else 0) + (if b.isNone then 2 else 0) + (if wordy a == wordy b then 32 else if !wordy a then 20 else 24) + (if !wordy a then 64 else 0) + (if !wordy b then 128 else 0)
def IsPlace (h : Option UInt8 → Option UInt8 → Bool) (l : List UInt64) : Prop := ∃ k, l = [0, 0, 0, k, 5] ∧ k < 256 ∧ ∀ a b, (bits a b &&& k == 0) = !h a b
def Code : St → List UInt64 → Prop
  | .nothing, l => l = [7]
  | .empty, l => l = [6]
  | .set s, l => IsSet s l
  | .place h, l => IsPlace h l
  | .mark n, l => (0 < n ∧ n < 2 ^ 32) ∧ l = [0, 0, 0, UInt64.ofNat (n * 256 + 48), 5]
  | .seq u f p q, l => ∃ lp lq k, l = lp ++ (lq ++ [if u then 1 else 0, f, k, 2]) ∧ k.toNat = lq.length ∧ Code p lp ∧ Code q lq
  | .alt p q, l => ∃ lp lq k, l = lp ++ (lq ++ [0, 0, k, 3]) ∧ k.toNat = lq.length ∧ Code p lp ∧ Code q lq
  | .star f p, l => ∃ lp, l = lp ++ [0, f, 4] ∧ Code p lp
/-- the byte that is read, 256 for none -/
def codeOf : Option UInt8 → UInt64
  | some c => c.toUInt64
  | none => 256
theorem larger_when (f k : UInt64) (u : Bool) : larger f (if (if u then (1 : UInt64) else 0) == 1 then k else 0) = larger f (if u then k else 0) := by cases u <;> rfl
theorem nul_seq (x y : Bool) : (if ((if y then (1 : UInt64) else 0) == 1) = true then (if x then 1 else 0) else 0 : UInt64) = if (x && y) = true then 1 else 0 := by cases x <;> cases y <;> rfl
theorem nul_alt (x y : Bool) : (if ((if x then (1 : UInt64) else 0) == 1) = true then 1 else (if y then 1 else 0) : UInt64) = if (x || y) = true then 1 else 0 := by cases x <;> cases y <;> rfl
theorem nul_place (x : UInt64) (y : Bool) (h : (x == 0) = !y) : (if (x == 0) = true then 0 else 1 : UInt64) = if y = true then 1 else 0 := by rw [h]; cases y <;> rfl
theorem div64 (c : UInt8) : (c.toUInt64 / 64).toNat = c.toNat / 64 := by rw [UInt64.toNat_div]; simp
theorem fits_byte {s l} (h : IsSet s l) (b pre post : Buf) (e t : UInt64) (c : Option UInt8) (hb : b = pre ++ (l ++ post)) (he : e.toNat = pre.length + l.length) (hl : b.length < 2 ^ 60) (ht : t = bget b (e - 1)) :
    t < 2 ∧ (fitsByte t e (codeOf c) b == 1) = c.any s := by
  have hn : b.length = pre.length + l.length + post.length := by rw [hb]; simp; omega
  rcases h with ⟨d, rfl, rfl⟩ | ⟨w, hw, rfl, h⟩
  · simp only [List.length_cons, List.length_nil] at he hn
    have h0 : t = 0 := by rw [ht]; exact bget_at (pre ++ [0, 0, 0, d.toUInt64]) _ post (by simp [hb]) (by rw [sub_nat _ _ (by simp; omega)]; simp; omega)
    have h1 : bget b (e - 2) = d.toUInt64 := bget_at (pre ++ [0, 0, 0]) _ (0 :: post) (by simp [hb]) (by rw [sub_nat _ _ (by simp; omega)]; simp; omega)
    refine ⟨by rw [h0]; decide, ?_⟩
    rw [h0, fitsByte, if_pos (by decide), h1]
    cases c with
    | none =>
      show ((if (d.toUInt64 == 256) = true then (1 : UInt64) else 0) == 1) = false
      rw [bit, beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj]; have := d.toNat_lt; simp; omega
    | some c =>
      show ((if (d.toUInt64 == c.toUInt64) = true then (1 : UInt64) else 0) == 1) = (c == d)
      rw [bit, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, u8c]; exact eq_comm
  · simp only [List.length_append, hw, List.length_cons, List.length_nil] at he hn
    have h0 : t = 1 := by rw [ht]; exact bget_at (pre ++ w) _ post (by simp [hb]) (by rw [sub_nat _ _ (by simp; omega)]; simp; omega)
    refine ⟨by rw [h0]; decide, ?_⟩
    rw [h0, fitsByte, if_neg (by decide)]
    cases c with
    | none => rfl
    | some c =>
      have hc := c.toNat_lt
      have hj : c.toNat / 64 < w.length := by omega
      have h1 : bget b (e - 5 + c.toUInt64 / 64) = w.getD (c.toNat / 64) 0 := by
        refine bget_at (pre ++ w.take (c.toNat / 64)) _ (w.drop (c.toNat / 64 + 1) ++ 1 :: post) ?_ ?_
        · have hw' : w = w.take (c.toNat / 64) ++ w[c.toNat / 64] :: w.drop (c.toNat / 64 + 1) := by rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
          have : w ++ 1 :: post = (w.take (c.toNat / 64) ++ w[c.toNat / 64] :: w.drop (c.toNat / 64 + 1)) ++ 1 :: post := congrArg (· ++ 1 :: post) hw'
          rw [hb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; simp only [List.append_assoc, List.cons_append, List.nil_append, Option.getD_some] at this ⊢; rw [this]
        · have := div64 c
          rw [add_nat _ _ (by rw [sub_nat _ _ (by simp; omega), this]; simp; omega), sub_nat _ _ (by simp; omega), this]; simp; omega
      show ((if c.toUInt64 < 256 then bitOf c.toUInt64 (bget b (e - 5 + c.toUInt64 / 64)) else 0) == 1) = s c
      rw [if_pos (by rw [lt64]; simp; omega), h1, h c]; exact bit _
theorem kind_at {b : Buf} (pre l : Buf) (k : UInt64) (post : Buf) (e : UInt64) (hb : b = pre ++ (l ++ [k] ++ post)) (he : e.toNat = pre.length + (l ++ [k]).length) : bget b (e - 1) = k := by
  simp at he; exact bget_at (pre ++ l) _ post (by simp [hb]) (by rw [sub_nat _ _ (by simp; omega)]; simp; omega)
/-- a mark holds everywhere -/
theorem bits_mark (a b : Option UInt8) (n : Nat) (hn : n < 2 ^ 32) : (bits a b &&& UInt64.ofNat (n * 256 + 48) == 0) = false := by
  have h : ∀ x y z u w : Bool, ((if x then 1 else 0) + (if y then 2 else 0) + (if z then 32 else if u then 20 else 24) + (if u then 64 else 0) + (if w then 128 else 0) : UInt64).toNat < 256 ∧
      ((if x then 1 else 0) + (if y then 2 else 0) + (if z then 32 else if u then 20 else 24) + (if u then 64 else 0) + (if w then 128 else 0) : UInt64).toNat &&& 48 ≠ 0 := by decide
  obtain ⟨h1, h2⟩ := h a.isNone b.isNone (wordy a == wordy b) (!wordy a) (!wordy b)
  rw [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  intro q
  have q' : (bits a b).toNat &&& (n * 256 + 48) = 0 := q
  have := congrArg (· % 256) q'
  simp only [show (256 : Nat) = 2 ^ 8 from rfl, Nat.and_mod_two_pow] at this
  rw [show (n * 2 ^ 8 + 48) % 2 ^ 8 = 48 by omega, Nat.mod_eq_of_lt (show (bits a b).toNat < 2 ^ 8 from h1)] at this
  exact h2 this
theorem pass_eq (c a a' : Option UInt8) (t : St) : ∀ (n : Nat) (l pre post b : Buf) (e k : UInt64), Code t l → b = pre ++ (l ++ post) → e.toNat = pre.length + l.length → b.length < 2 ^ 60 → l.length ≤ n →
    ∃ l', Code (t.pass c a a' k).t l' ∧ l'.length = l.length ∧ (pass n e k (codeOf c) (bits a a') b).b = pre ++ (l' ++ post) ∧
      (pass n e k (codeOf c) (bits a a') b).nul = (if (t.pass c a a' k).u then 1 else 0) ∧ (pass n e k (codeOf c) (bits a a') b).fin = (t.pass c a a' k).f ∧ (pass n e k (codeOf c) (bits a a') b).live = (t.pass c a a' k).live := by
  induction t with
  | nothing =>
    intro n l pre post b e k h hb he hl hn; cases h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    have h1 := kind_at pre [] 7 post e hb he
    refine ⟨[7], rfl, rfl, ?_⟩; simp only [pass, h1]; exact ⟨hb, rfl, rfl, rfl⟩
  | empty =>
    intro n l pre post b e k h hb he hl hn; cases h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    have h1 := kind_at pre [] 6 post e hb he
    refine ⟨[6], rfl, rfl, ?_⟩; simp only [pass, h1]; exact ⟨hb, rfl, rfl, rfl⟩
  | set s =>
    intro n l pre post b e k h hb he hl hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by rcases h with ⟨d, rfl, _⟩ | ⟨w, hw, rfl, _⟩ <;> simp at hn <;> omega)
    obtain ⟨h1, h2⟩ := fits_byte h b pre post e _ c hb he hl rfl
    refine ⟨l, h, rfl, ?_⟩; simp only [pass, h1, h2, if_true, St.pass]; exact ⟨hb, rfl, trivial, trivial⟩
  | place h =>
    rintro n l pre post b e k ⟨m, rfl, hm', hm⟩ hb he hl hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    have h1 := kind_at pre [0, 0, 0, m] 5 post e hb he
    have h2 : bget b (e - 2) = m := bget_at (pre ++ [0, 0, 0]) _ (5 :: post) (by simp [hb]) (by simp at he; rw [sub_nat _ _ (by simp; omega)]; simp; omega)
    refine ⟨_, ⟨m, rfl, hm', hm⟩, rfl, ?_⟩; simp only [pass, h1, h2, St.pass]
    refine ⟨hb, ?_, rfl, rfl⟩
    show (if bits a a' &&& m == 0 then (0 : UInt64) else 1) = _
    exact nul_place _ _ (hm a a')
  | mark i =>
    rintro n l pre post b e k ⟨hi, rfl⟩ hb he hl hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    have h1 := kind_at pre [0, 0, 0, UInt64.ofNat (i * 256 + 48)] 5 post e hb he
    have h2 : bget b (e - 2) = UInt64.ofNat (i * 256 + 48) := bget_at (pre ++ [0, 0, 0]) _ (5 :: post) (by simp [hb]) (by simp at he; rw [sub_nat _ _ (by simp; omega)]; simp; omega)
    refine ⟨_, ⟨hi, rfl⟩, rfl, ?_⟩; simp only [pass, h1, h2, St.pass]
    refine ⟨hb, ?_, rfl, rfl⟩
    show (if bits a a' &&& _ == 0 then (0 : UInt64) else 1) = _
    rw [bits_mark a a' i hi.2]; rfl
  | seq u f p q hp hq =>
    rintro n l pre post b e k ⟨lp, lq, j, rfl, hj, cp, cq⟩ hb he hl hn
    simp only [List.length_append, List.length_cons, List.length_nil] at he hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hbl : b.length = pre.length + lp.length + lq.length + 4 + post.length := by rw [hb]; simp; omega
    have h1 : bget b (e - 1) = 2 := bget_at (pre ++ lp ++ lq ++ [if u then 1 else 0, f, j]) _ post (by simp [hb]) (by rw [sub_nat _ _ (by simp; omega)]; simp; omega)
    have h2 : bget b (e - 2) = j := bget_at (pre ++ lp ++ lq ++ [if u then 1 else 0, f]) _ (2 :: post) (by simp [hb]) (by rw [sub_nat _ _ (by simp; omega)]; simp; omega)
    have h3 : bget b (e - 3) = f := bget_at (pre ++ lp ++ lq ++ [if u then 1 else 0]) _ (j :: 2 :: post) (by simp [hb]) (by rw [sub_nat _ _ (by simp; omega)]; simp; omega)
    have h4 : bget b (e - 4) = if u then 1 else 0 := bget_at (pre ++ lp ++ lq) _ (f :: j :: 2 :: post) (by simp [hb]) (by rw [sub_nat _ _ (by simp; omega)]; simp; omega)
    have e4 : (e - 4).toNat = pre.length + lp.length + lq.length := by rw [sub_nat _ _ (by simp; omega)]; simp; omega
    have ep : (e - 4 - j).toNat = pre.length + lp.length := by rw [sub_nat _ _ (by omega)]; omega
    obtain ⟨lp', a1, a2, a3, a4, a5, a6⟩ := hp n lp pre (lq ++ [if u then 1 else 0, f, j, 2] ++ post) b (e - 4 - j) k cp (by simp [hb]) ep hl (by omega)
    obtain ⟨lq', b1, b2, b3, b4, b5, b6⟩ := hq n lq (pre ++ lp') ([if u then 1 else 0, f, j, 2] ++ post) (pass n (e - 4 - j) k (codeOf c) (bits a a') b).b (e - 4) (larger f (if u then k else 0)) cq
      (by rw [a3]; simp) (by rw [e4]; simp [a2]) (by rw [a3]; simp [a2]; omega) (by omega)
    refine ⟨lp' ++ (lq' ++ [if (p.pass c a a' k).u then 1 else 0, (p.pass c a a' k).f, j, 2]), ⟨lp', lq', j, rfl, by rw [b2]; exact hj, a1, b1⟩, by simp [a2, b2], ?_⟩
    simp only [pass, h1, h2, h3, h4, larger_when, a4, a5, a6, b3, b4, b5, b6]
    rw [if_neg (by decide), if_pos (by decide)]
    refine ⟨?_, ?_, ?_, rfl⟩
    · have s1 := bset_at (i := e - 4) (pre ++ lp' ++ lq') (if u then 1 else 0) (f :: j :: 2 :: post) (if (p.pass c a a' k).u then 1 else 0) (b := pre ++ lp' ++ (lq' ++ ([if u then 1 else 0, f, j, 2] ++ post))) (by simp) (by simp [a2, b2, e4]; omega)
      rw [s1]
      rw [bset_at (pre ++ lp' ++ lq' ++ [if (p.pass c a a' k).u then 1 else 0]) f (j :: 2 :: post) _ (by simp) (by rw [sub_nat _ _ (by simp; omega)]; simp [a2, b2]; omega)]; simp
    · exact nul_seq _ _
    · rfl
  | alt p q hp hq =>
    rintro n l pre post b e k ⟨lp, lq, j, rfl, hj, cp, cq⟩ hb he hl hn
    simp only [List.length_append, List.length_cons, List.length_nil] at he hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hbl : b.length = pre.length + lp.length + lq.length + 4 + post.length := by rw [hb]; simp; omega
    have h1 : bget b (e - 1) = 3 := bget_at (pre ++ lp ++ lq ++ [0, 0, j]) _ post (by simp [hb]) (by rw [sub_nat _ _ (by simp; omega)]; simp; omega)
    have h2 : bget b (e - 2) = j := bget_at (pre ++ lp ++ lq ++ [0, 0]) _ (3 :: post) (by simp [hb]) (by rw [sub_nat _ _ (by simp; omega)]; simp; omega)
    have e4 : (e - 4).toNat = pre.length + lp.length + lq.length := by rw [sub_nat _ _ (by simp; omega)]; simp; omega
    have ep : (e - 4 - j).toNat = pre.length + lp.length := by rw [sub_nat _ _ (by omega)]; omega
    obtain ⟨lp', a1, a2, a3, a4, a5, a6⟩ := hp n lp pre (lq ++ [0, 0, j, 3] ++ post) b (e - 4 - j) k cp (by simp [hb]) ep hl (by omega)
    obtain ⟨lq', b1, b2, b3, b4, b5, b6⟩ := hq n lq (pre ++ lp') ([0, 0, j, 3] ++ post) (pass n (e - 4 - j) k (codeOf c) (bits a a') b).b (e - 4) k cq
      (by rw [a3]; simp) (by rw [e4]; simp [a2]) (by rw [a3]; simp [a2]; omega) (by omega)
    refine ⟨lp' ++ (lq' ++ [0, 0, j, 3]), ⟨lp', lq', j, rfl, by rw [b2]; exact hj, a1, b1⟩, by simp [a2, b2], ?_⟩
    simp only [pass, h1, h2, a4, a5, a6, b3, b4, b5, b6]
    rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    refine ⟨by simp, ?_, rfl, rfl⟩
    exact nul_alt _ _
  | star f p hp =>
    rintro n l pre post b e k ⟨lp, rfl, cp⟩ hb he hl hn
    simp only [List.length_append, List.length_cons, List.length_nil] at he hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hbl : b.length = pre.length + lp.length + 3 + post.length := by rw [hb]; simp; omega
    have h1 : bget b (e - 1) = 4 := bget_at (pre ++ lp ++ [0, f]) _ post (by simp [hb]) (by rw [sub_nat _ _ (by simp; omega)]; simp; omega)
    have h2 : bget b (e - 2) = f := bget_at (pre ++ lp ++ [0]) _ (4 :: post) (by simp [hb]) (by rw [sub_nat _ _ (by simp; omega)]; simp; omega)
    obtain ⟨lp', a1, a2, a3, a4, a5, a6⟩ := hp n lp pre ([0, f, 4] ++ post) b (e - 3) (larger f k) cp (by simp [hb]) (by rw [sub_nat _ _ (by simp; omega)]; simp; omega) hl (by omega)
    refine ⟨lp' ++ [0, (p.pass c a a' (larger f k)).f, 4], ⟨lp', rfl, a1⟩, by simp [a2], ?_⟩
    simp only [pass, h1, h2, a3, a5, a6]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    refine ⟨?_, rfl, rfl, rfl⟩
    rw [bset_at (pre ++ lp' ++ [0]) f (4 :: post) _ (by simp) (by rw [sub_nat _ _ (by simp; omega)]; simp [a2]; omega)]; simp
/-- the text `l` from i to e: `here` sees the last byte before the place j and the next one -/
theorem here_eq {x : List UInt8} {i j e : UInt64} {l l' : List UInt8} (h : Seg x i j l) (h' : Seg x j e l') : here x i j e = bits l.getLast? l'.head? := by
  have w : ∀ c : UInt8, wordByte c.toUInt64 = if wordy (some c) then 1 else 0 := allBytes (by decide)
  have hp : (if i < j then wordByte (rd x (j - 1)) else 0) = if wordy l.getLast? then 1 else 0 := by
    rcases List.eq_nil_or_concat l with rfl | ⟨a, c, q⟩
    · rw [if_neg h.nil]; rfl
    · rw [List.concat_eq_append] at q; subst q; obtain ⟨h1, h2, _⟩ := h.snoc; rw [if_pos h1, h2, w]; simp
  have hq : (if j < e then wordByte (rd x j) else 0) = if wordy l'.head? then 1 else 0 := by
    cases l' with
    | nil => rw [if_neg h'.nil]; rfl
    | cons c a => obtain ⟨h1, h2, _⟩ := h'.cons; rw [if_pos h1, h2, w]; rfl
  have h1 : (i == j) = l.getLast?.isNone := by rw [Bool.eq_iff_iff, beq_iff_eq, h.empty_iff]; simp
  have h2 : (j == e) = l'.head?.isNone := by rw [Bool.eq_iff_iff, beq_iff_eq, h'.empty_iff]; simp
  simp only [here, hp, hq, h1, h2, bits]
  cases wordy l.getLast? <;> cases wordy l'.head? <;> rfl
/-- the buffer holds the pattern `t` between `pre` and `post` -/
structure Held (t : St) (pre post : Buf) (z : UInt64) (b : Buf) : Prop where
  code : ∃ l, Code t l ∧ b = pre ++ (l ++ post) ∧ z.toNat = pre.length + l.length ∧ l.length ≤ 65536
  size : b.length < 2 ^ 60
theorem Held.pass {t pre post z b} (h : Held t pre post z b) (c a a' : Option UInt8) (k : UInt64) :
    Held (t.pass c a a' k).t pre post z (pass 65536 z k (codeOf c) (bits a a') b).b ∧ (pass 65536 z k (codeOf c) (bits a a') b).nul = (if (t.pass c a a' k).u then 1 else 0) ∧
      (pass 65536 z k (codeOf c) (bits a a') b).fin = (t.pass c a a' k).f ∧ (pass 65536 z k (codeOf c) (bits a a') b).live = (t.pass c a a' k).live := by
  obtain ⟨⟨l, h1, h2, h3, h4⟩, h5⟩ := h
  obtain ⟨l', a1, a2, a3, a4, a5, a6⟩ := pass_eq c a a' t 65536 l pre post b z k h1 h2 h3 h5 h4
  refine ⟨⟨⟨l', a1, a3, by omega, by omega⟩, ?_⟩, a4, a5, a6⟩
  rw [a3]; rw [h2] at h5; simp only [List.length_append] at h5 ⊢; omega
/-- 1 for true -/
def oneIf (q : Bool) : UInt64 := if q then 1 else 0
theorem scan_eq {pre post z} (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i j e : UInt64) (l0 : List UInt8) (r : Res) (b : Buf), Seg x i j l0 → Seg x j e l → l.length < n → Held r.t pre post z b →
    Held (St.scan l r).1 pre post z (scan n x z i j e (if r.u then 1 else 0) r.f b).b ∧ (scan n x z i j e (if r.u then 1 else 0) r.f b).ok = oneIf (St.scan l r).2 := by
  induction l with
  | nil =>
    intro n x i j e l0 r b _ h' hn hb
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    simp only [scan, bit, St.scan, if_neg h'.nil]
    by_cases q : (r.u || r.f != 0) = true
    · rw [if_pos q, q]; exact ⟨hb, rfl⟩
    · rw [if_neg q]; simp only [Bool.not_eq_true] at q; rw [q]; exact ⟨hb, rfl⟩
  | cons c l ih =>
    intro n x i j e l0 r b h h' hn hb
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    obtain ⟨g1, g2, g3, _⟩ := h'.cons
    have h0 : Seg x i (j + 1) (l0 ++ [c]) := by
      obtain ⟨k, k1, k2⟩ := (h'.of_eq (show c :: l = [c] ++ l from rfl)).append
      have : j + 1 = k := k1.cons.2.2.1.nil_eq
      rw [this]; exact h.join k1
    simp only [scan, bit, St.scan, if_pos g1]
    by_cases q : (r.u || r.f != 0) = true
    · rw [if_pos q, if_pos q]; exact ⟨hb, rfl⟩
    · rw [if_neg q, if_neg q, g2, here_eq h0 g3]
      have hl : (l0 ++ [c]).getLast? = some c := by simp
      rw [hl]
      obtain ⟨a1, a2, a3, _⟩ := hb.pass (some c) (some c) l.head? 1
      simp only [show c.toUInt64 = codeOf (some c) from rfl, a2, a3]
      exact ih n x i (j + 1) e (l0 ++ [c]) _ _ h0 g3 (by simpa using hn) a1
/-- **`search` on the line `l`**: 1 if `St.search` finds a match; the pattern stays in the buffer -/
theorem search_eq {t pre post z b x i e l} (hb : Held t pre post z b) (h : Seg x i e l) (hx : l.length < len' x) :
    Held (t.search l).1 pre post z (search x z i e b).b ∧ (search x z i e b).ok = oneIf (t.search l).2 := by
  have h0 : Seg x i i [] := Seg.none h.1 (by have := h.le; omega)
  obtain ⟨a1, a2, a3, _⟩ := hb.pass none none l.head? 0
  simp only [search, here_eq h0 h, List.getLast?_nil, show (256 : UInt64) = codeOf none from rfl, a2, a3]
  exact scan_eq l (len' x) x i i e [] _ _ h0 h hx a1
