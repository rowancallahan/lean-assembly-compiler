-- uses: Text Lit Num Skip
/-- the value of the last operand that starts with `name` -/
def valueIn (name : List UInt8) (args : List (List UInt8)) (r : Option (List UInt8)) : Option (List UInt8) := args.foldl (fun r a => if name.isPrefixOf a then some (a.drop name.length) else r) r
def numberIn (name : List UInt8) (d : Nat) (args : List (List UInt8)) : Option Nat := match valueIn name args none with | none => some d | some a => number a
def small (b : UInt8) : UInt8 := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b
def large (b : UInt8) : UInt8 := if 97 ≤ b ∧ b ≤ 122 then b - 32 else b
def conversion : Option (List UInt8) → Option (UInt8 → UInt8)
  | none => some id
  | some a => if a = text "lcase" then some small else if a = text "ucase" then some large else none
def known (a : List UInt8) : Bool := (text "bs=").isPrefixOf a || (text "skip=").isPrefixOf a || (text "count=").isPrefixOf a || (text "conv=").isPrefixOf a
/-- `count` blocks of `bs` bytes behind the first `skip` ones. Without `count` it is 1048576, more than any input of the launcher has -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match args.all known, numberIn (text "bs=") 512 args, numberIn (text "skip=") 0 args, numberIn (text "count=") 1048576 args, conversion (valueIn (text "conv=") args none) with
  | true, some b, some s, some k, some f => if 1 ≤ b ∧ b ≤ 1048576 ∧ s ≤ 1048576 ∧ k ≤ 1048576 then (0, ((inp.drop (b * s)).take (b * k)).map f) else (1, [])
  | _, _, _, _, _ => (1, [])
/-- what `valueAt` gives for a value that is there or not -/
def Found (x : List UInt8) (r : UInt64) (o : Option (List UInt8)) : Prop := match o with | none => r = 0 | some a => r ≠ 0 ∧ IsAt x r a
theorem starts {x i a} (h : IsAt x i a) (s : UInt64) (w : List UInt8) (hs : 0 ∉ unpack 8 s ∧ unpack 8 s = w) : (lit 8 x i s == 1) = w.isPrefixOf a := by
  obtain ⟨h0, j, h1, h2⟩ := h; rw [lit_eq 8 x i j s a h0 hs.1 h1 h2, hs.2]; cases w.isPrefixOf a <;> rfl
theorem valueAt_eq {x e} (s z : UInt64) (w : List UInt8) (hs : 0 ∉ unpack 8 s ∧ unpack 8 s = w) (hz : z.toNat = w.length) (as : List (List UInt8)) : ∀ (n : Nat) (i r : UInt64) (o : Option (List UInt8)), Seg x i e (words as) → (∀ a ∈ as, 0 ∉ a) → 0 < i.toNat → as.length ≤ n → Found x r o →
    Found x (valueAt n x i e s z r) (valueIn w as o) := by
  induction as with
  | nil => intro n i r o h _ _ _ hr; cases n <;> simpa [valueAt, h.nil, valueIn] using hr
  | cons a as ih =>
    intro n i r o h ha hi hn hr
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨g1, g2, g3, g4⟩ := arg_step h (ha a (by simp))
    have a0 := ha a (by simp)
    have le := g1.le
    rw [valueAt, if_pos g4, starts ⟨a0, _, g1, g2⟩ s w hs]
    show Found x _ (valueIn w as (if w.isPrefixOf a then some (a.drop w.length) else o))
    refine ih n _ _ _ g3 (fun b hb => ha b (by simp [hb])) (by rw [num_succ _ (by omega)]; omega) (by simpa using hn) ?_
    by_cases q : w.isPrefixOf a
    · have wl : z.toNat ≤ a.length := by rw [hz]; exact (List.isPrefixOf_iff_prefix.1 q).length_le
      have k := g1.skip z wl
      rw [if_pos q, if_pos q]
      refine ⟨fun r => ?_, fun r => a0 (List.mem_of_mem_drop r), _, hz ▸ k, g2⟩
      have := k.le; rw [r] at this; simp at this; have := UInt64.toNat_add i z; rw [r] at this; simp at this; omega
    · rw [if_neg q, if_neg q]; exact hr
theorem strange_eq {x e} (as : List (List UInt8)) : ∀ (n : Nat) (i : UInt64), Seg x i e (words as) → (∀ a ∈ as, 0 ∉ a) → as.length ≤ n → strange n x i e = if as.all known then 0 else 1 := by
  induction as with
  | nil => intro n i h _ _; cases n <;> simp [strange, h.nil]
  | cons a as ih =>
    intro n i h ha hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨g1, g2, g3, g4⟩ := arg_step h (ha a (by simp))
    have at_ : IsAt x i a := ⟨ha a (by simp), _, g1, g2⟩
    rw [strange, if_neg (by simp [g4]), starts at_ 0x3d7362 (text "bs=") (by decide), starts at_ 0x3d70696b73 (text "skip=") (by decide), starts at_ 0x3d746e756f63 (text "count=") (by decide), starts at_ 0x3d766e6f63 (text "conv=") (by decide),
      ih n _ g3 (fun b hb => ha b (by simp [hb])) (by simpa using hn), List.all_cons]
    show (if known a = true then _ else _) = _
    cases known a <;> simp
theorem numberAt_eq {x r o} (d : UInt64) (h : Found x r o) : (numberAt x r d).toNat = (match o with | none => some d.toNat | some a => number a).getD 2199023255552 := by
  cases o with
  | none => rw [numberAt, if_pos (by simpa [Found] using h)]; rfl
  | some a => obtain ⟨h0, h1, j, h2, h3⟩ := h; rw [numberAt, if_neg (by simpa using h0), num_eq h1 h2 h3]
theorem go_eq (c : UInt64) (f : UInt8 → UInt8) (hc : ∀ b : UInt8, conv c b.toUInt64 = (f b).toUInt64) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (o : List UInt8), Seg x i e l → l.length ≤ n → go n x c i e o = o ++ l.map f := by
  induction l with
  | nil => intro n x i e o h _; cases n <;> simp [go, h.nil]
  | cons b l ih =>
    intro n x i e o h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    rw [go, if_pos g1, g2, hc, ih n x _ e _ g3 (by simpa using hn)]; simp [put]
theorem conv_eq {x r o} (h : Found x r o) :
    match conversion o with
    | some f => (if r == 0 then 0 else if isArg 8 x r 0x657361636c == 1 then 1 else if isArg 8 x r 0x6573616375 == 1 then 2 else 3 : UInt64) ≠ 3 ∧ ∀ b : UInt8, conv (if r == 0 then 0 else if isArg 8 x r 0x657361636c == 1 then 1 else if isArg 8 x r 0x6573616375 == 1 then 2 else 3) b.toUInt64 = (f b).toUInt64
    | none => (if r == 0 then 0 else if isArg 8 x r 0x657361636c == 1 then 1 else if isArg 8 x r 0x6573616375 == 1 then 2 else 3 : UInt64) = 3 := by
  cases o with
  | none => have h : r = 0 := h; subst h; exact ⟨by simp, fun b => by simp [conv]⟩
  | some a =>
    obtain ⟨h0, h1⟩ := h
    have k1 := h1.word 0x657361636c (text "lcase") (by decide); have k2 := h1.word 0x6573616375 (text "ucase") (by decide)
    simp only [k1, k2, conversion, beq_iff_eq, h0, if_false, decide_eq_true_eq]
    by_cases q : a = text "lcase"
    · simp only [if_pos q]; exact ⟨by decide, allBytes (by decide)⟩
    · simp only [if_neg q]; by_cases q' : a = text "ucase"
      · simp only [if_pos q']; exact ⟨by decide, allBytes (by decide)⟩
      · simp only [if_neg q']
theorem dd_correct : Correct m spec 0 := by
  intro args fs inp hf h
  obtain rfl := List.eq_nil_of_length_eq_zero hf
  obtain ⟨h1, hi, h3⟩ := block_at h
  rw [List.flatMap_nil, List.nil_append] at hi
  have h0 := h.zero
  generalize block args [] inp = x at *
  have wl : args.length ≤ len' x := Nat.le_trans (by
    clear h1 h3 h h0; induction args with
    | nil => simp
    | cons a as ih => have := ih; simp only [words, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega) h1.fuel
  have val := fun (s z : UInt64) (w : List UInt8) hs hz => valueAt_eq s z w hs hz args (len' x) 1 0 none h1 h0 (by decide) wl rfl
  have b1 := numberAt_eq 512 (val 0x3d7362 3 (text "bs=") (by decide) (by decide))
  have s1 := numberAt_eq 0 (val 0x3d70696b73 5 (text "skip=") (by decide) (by decide))
  have k1 := numberAt_eq 1048576 (val 0x3d746e756f63 6 (text "count=") (by decide) (by decide))
  have c1 := conv_eq (val 0x3d766e6f63 5 (text "conv=") (by decide) (by decide))
  have st := strange_eq args (len' x) 1 h1 h0 wl
  rw [m, spec]
  simp only [show (512 : UInt64).toNat = 512 from rfl, show (0 : UInt64).toNat = 0 from rfl, show (1048576 : UInt64).toNat = 1048576 from rfl] at b1 s1 k1
  change _ = (numberIn (text "bs=") 512 args).getD _ at b1
  change _ = (numberIn (text "skip=") 0 args).getD _ at s1
  change _ = (numberIn (text "count=") 1048576 args).getD _ at k1
  simp only [st]
  generalize numberAt x (valueAt (len' x) x 1 (argsEnd x) 0x3d7362 3 0) 512 = b at *
  generalize numberAt x (valueAt (len' x) x 1 (argsEnd x) 0x3d70696b73 5 0) 0 = s at *
  generalize numberAt x (valueAt (len' x) x 1 (argsEnd x) 0x3d746e756f63 6 0) 1048576 = k at *
  generalize (if valueAt (len' x) x 1 (argsEnd x) 0x3d766e6f63 5 0 == 0 then 0 else if isArg 8 x (valueAt (len' x) x 1 (argsEnd x) 0x3d766e6f63 5 0) 0x657361636c == 1 then 1 else if isArg 8 x (valueAt (len' x) x 1 (argsEnd x) 0x3d766e6f63 5 0) 0x6573616375 == 1 then 2 else 3 : UInt64) = c at *
  have cond : ((if args.all known then 0 else 1 : UInt64) == 1 || b == 0 || 1048576 < b || 1048576 < s || 1048576 < k || c == 3) = true ↔ args.all known = false ∨ b.toNat = 0 ∨ 1048576 < b.toNat ∨ 1048576 < s.toNat ∨ 1048576 < k.toNat ∨ c = 3 := by
    have : ((if args.all known then 0 else 1 : UInt64) == 1) = !args.all known := by cases args.all known <;> rfl
    have z : (b = 0) = (b.toNat = 0) := by rw [← UInt64.toNat_inj]; rfl
    simp only [this, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, lt64, UInt64.reduceToNat, z, or_assoc]; simp
  have wrong : ∀ r : UInt8 × List UInt8, r = (1, []) → put [] 1 = r.1 :: r.2 := fun r hr => by rw [hr]; rfl
  cases e1 : args.all known with
  | false => rw [e1] at cond; rw [if_pos (cond.2 (.inl rfl))]; exact wrong _ rfl
  | true =>
    rw [e1] at cond
    cases e2 : numberIn (text "bs=") 512 args with
    | none => rw [e2] at b1; simp at b1; rw [if_pos (cond.2 (by simp [b1]))]; exact wrong _ rfl
    | some b' => cases e3 : numberIn (text "skip=") 0 args with
      | none => rw [e3] at s1; simp at s1; rw [if_pos (cond.2 (by simp [s1]))]; exact wrong _ rfl
      | some s' => cases e4 : numberIn (text "count=") 1048576 args with
        | none => rw [e4] at k1; simp at k1; rw [if_pos (cond.2 (by simp [k1]))]; exact wrong _ rfl
        | some k' => cases e5 : conversion (valueIn (text "conv=") args none) with
          | none => rw [e5] at c1; rw [if_pos (cond.2 (by simp [c1]))]; exact wrong _ rfl
          | some f =>
            rw [e2] at b1; rw [e3] at s1; rw [e4] at k1; rw [e5] at c1
            simp only [Option.getD_some] at b1 s1 k1
            subst b1; subst s1; subst k1
            dsimp only
            by_cases q : 1 ≤ b.toNat ∧ b.toNat ≤ 1048576 ∧ s.toNat ≤ 1048576 ∧ k.toNat ≤ 1048576
            · rw [if_neg (fun r => by have := cond.1 r; simp only [c1.1, reduceCtorEq, false_or, or_false, Bool.true_eq_false] at this; omega), if_pos q]
              have m1 : (b * s).toNat = b.toNat * s.toNat := by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul q.2.1 q.2.2.1) (by decide))]
              have m2 : (b * k).toNat = b.toNat * k.toNat := by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul q.2.1 q.2.2.2) (by decide))]
              have t1 := (skipBytes_eq (b * s) hi).2
              have t2 := (skipBytes_eq (b * k) t1).1
              rw [m1] at t2; rw [m2] at t2
              rw [go_eq c f c1.2 _ (len' x) x _ _ _ t2 t2.fuel]; rfl
            · rw [if_pos (cond.2 (by omega)), if_neg q]; rfl
