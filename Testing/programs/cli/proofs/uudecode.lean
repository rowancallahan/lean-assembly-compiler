-- uses: Text Args Uu Chars Lit OptSpec Opts
/-! Partial: nothing is said about wrong input. What is proved: uudecode gives back every input of uuencode (`uu` is proved to be its output). -/
theorem six_back : ∀ (m : Bool) (k : Fin 64), sixOf (if m then 1 else 0) (sixChar m k.val).toUInt64 = UInt64.ofNat k.val ∧ sixChar m k.val ≠ 10 ∧ (m = true → sixChar m k.val ≠ 61) := by decide
theorem six_nat (m : Bool) (k : Nat) (h : k < 64) : (sixOf (if m then 1 else 0) (sixChar m k).toUInt64).toNat = k ∧ sixChar m k ≠ 10 ∧ (m = true → sixChar m k ≠ 61) := by
  obtain ⟨h1, h2⟩ := six_back m ⟨k, h⟩; refine ⟨?_, h2⟩; simp only at h1; rw [h1]; simp; omega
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
theorem groups_back (m : Bool) (n : Nat) : ∀ (x : List UInt8) (i j k : UInt64) (l o : List UInt8), Seg x i j (fours m l) → k.toNat = l.length → l.length ≤ n → groups n x (if m then 1 else 0) i k o = o ++ l := by
  induction n with
  | zero => intro x i j k l o _ _ hn; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; simp [groups]
  | succ n ih =>
    intro x i j k l o h hk hn
    have num : ∀ c : UInt64, c.toNat = l.length → k = c := fun c hc => UInt64.toNat_inj.1 (by omega)
    match l, h, hk, hn, num with
    | [], _, _, _, num => rw [num 0 rfl]; simp [groups]
    | [a], h, _, _, num =>
      have ha := a.toNat_lt
      obtain ⟨r, s, hr⟩ : ∃ r s, fours m [a] = [sixChar m ((a.toNat * 65536 + (0 : UInt8).toNat * 256 + (0 : UInt8).toNat) / 262144), sixChar m ((a.toNat * 65536 + (0 : UInt8).toNat * 256 + (0 : UInt8).toNat) / 4096 % 64), r, s] := by cases m <;> exact ⟨_, _, rfl⟩
      obtain ⟨g1, g2, _, _, _⟩ := quad (h.of_eq hr)
      obtain ⟨b1, _⟩ := bytes_back a 0 0 _ _ (UInt64.ofNat ((a.toNat * 65536 + (0 : UInt8).toNat * 256 + (0 : UInt8).toNat) / 64 % 64)) (UInt64.ofNat ((a.toNat * 65536 + (0 : UInt8).toNat * 256 + (0 : UInt8).toNat) % 64))
        (six_nat m _ (by simp; omega)).1 (six_nat m _ (by omega)).1 (by simp; omega) (by simp; omega)
      rw [num 1 rfl, groups, if_neg (by decide)]; simp only [g1, g2, beq_self_eq_true, if_true, put, b1]
    | [a, b], h, _, _, num =>
      have ha := a.toNat_lt; have hb := b.toNat_lt
      obtain ⟨s, hr⟩ : ∃ s, fours m [a, b] = [sixChar m ((a.toNat * 65536 + b.toNat * 256 + (0 : UInt8).toNat) / 262144), sixChar m ((a.toNat * 65536 + b.toNat * 256 + (0 : UInt8).toNat) / 4096 % 64), sixChar m ((a.toNat * 65536 + b.toNat * 256 + (0 : UInt8).toNat) / 64 % 64), s] := by cases m <;> exact ⟨_, rfl⟩
      obtain ⟨g1, g2, g3, _, _⟩ := quad (h.of_eq hr)
      obtain ⟨b1, b2, _⟩ := bytes_back a b 0 _ _ _ (UInt64.ofNat ((a.toNat * 65536 + b.toNat * 256 + (0 : UInt8).toNat) % 64))
        (six_nat m _ (by simp; omega)).1 (six_nat m _ (by omega)).1 (six_nat m _ (by omega)).1 (by simp; omega)
      rw [num 2 rfl, groups, if_neg (by decide)]; simp only [g1, g2, g3, show ((2 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false, beq_self_eq_true, if_true, put, b1, b2]; simp
    | a :: b :: c :: l, h, hk, hn, num =>
      have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
      obtain ⟨g1, g2, g3, g4, g5⟩ := quad (t := fours m l) (h.of_eq rfl)
      obtain ⟨b1, b2, b3⟩ := bytes_back a b c _ _ _ _ (six_nat m _ (by omega)).1 (six_nat m _ (by omega)).1 (six_nat m _ (by omega)).1 (six_nat m _ (by omega)).1
      simp only [List.length_cons] at hk hn
      have ne : ∀ c : UInt64, c.toNat < 3 → (k == c) = false := fun c hc => by simp; intro q; rw [q] at hk; omega
      rw [groups]; simp only [ne 0 (by decide), ne 1 (by decide), ne 2 (by decide), Bool.false_eq_true, if_false, g1, g2, g3, g4, put, b1, b2, b3]
      rw [ih x _ j _ l _ g5 (by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega), hk]; simp) (by omega)]; simp
theorem fours_len (m : Bool) : ∀ l, (fours m l).length = (l.length + 2) / 3 * 4
  | [] => rfl
  | [a] => by cases m <;> simp [fours, four]
  | [a, b] => by cases m <;> simp [fours, four]
  | a :: b :: c :: l => by rw [fours, List.length_append, fours_len m l]; simp [four]; omega
theorem four_mem (m : Bool) (a b c d : UInt8) (h : d ∈ four m a b c) : d ≠ 10 ∧ (m = true → d ≠ 61) := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
  simp only [four, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact (six_nat m _ (by omega)).2
theorem fours_10 (m : Bool) : ∀ l, 10 ∉ fours m l
  | [] => by simp [fours]
  | [a] => fun h => by
    cases m
    · exact (four_mem _ _ _ _ _ h).1 rfl
    · simp only [fours, if_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h
      · exact (four_mem _ _ _ _ _ (List.mem_of_mem_take h)).1 rfl
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  | [a, b] => fun h => by
    cases m
    · exact (four_mem _ _ _ _ _ h).1 rfl
    · simp only [fours, if_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h
      · exact (four_mem _ _ _ _ _ (List.mem_of_mem_take h)).1 rfl
      · exact absurd h (by decide)
  | a :: b :: c :: l => fun h => by
    rw [fours, List.mem_append] at h; rcases h with h | h
    · exact (four_mem _ _ _ _ _ h).1 rfl
    · exact fours_10 m l h
/-- base64: the first character is no `=` (61), and the last two say how many bytes are missing -/
theorem fours_ends : ∀ l, l ≠ [] → (∃ p t, fours true l = p :: t ∧ p ≠ 61) ∧ ∃ u y z, fours true l = u ++ [y, z] ∧ (y = 61 ↔ l.length % 3 = 1) ∧ (z = 61 ↔ l.length % 3 ≠ 0)
  | [], h => absurd rfl h
  | [a], _ => ⟨⟨_, _, rfl, (four_mem true a 0 0 _ (by simp [four])).2 rfl⟩, [_, _], 61, 61, rfl, by simp, by simp⟩
  | [a, b], _ => ⟨⟨_, _, rfl, (four_mem true a b 0 _ (by simp [four])).2 rfl⟩, [_, _], _, 61, rfl, by simp; exact (four_mem true a b 0 _ (by simp [four])).2 rfl, by simp⟩
  | a :: b :: c :: l, _ => by
    refine ⟨⟨_, _, rfl, (four_mem true a b c _ (by simp [four])).2 rfl⟩, ?_⟩
    by_cases h : l = []
    · subst h; exact ⟨[_, _], _, _, rfl, by simp; exact (four_mem true a b c _ (by simp [four])).2 rfl, by simp; exact (four_mem true a b c _ (by simp [four])).2 rfl⟩
    · obtain ⟨_, u, y, z, h1, h2, h3⟩ := fours_ends l h
      refine ⟨four true a b c ++ u, y, z, by rw [fours, h1, List.append_assoc], ?_, ?_⟩
      · rw [h2]; simp only [List.length_cons]; omega
      · rw [h3]; simp only [List.length_cons]; omega
/-- a line whose text is known -/
theorem line_known {x i e a b} (h : Seg x i e (a ++ 10 :: b)) (ha : 10 ∉ a) : ∃ j, lineEnd (len' x) x i e = j ∧ Seg x i j a ∧ Seg x (nextLine j e) e b := by
  obtain ⟨j, h1, h2⟩ := h.append
  obtain ⟨g1, g2, g3, _⟩ := h2.cons
  refine ⟨j, lineEnd_eq a ha _ x i j e h1 (.inr ⟨g1, g2⟩) ?_, h1, ?_⟩
  · have := h1.le; have := h2.le; simp at this; unfold len'; omega
  · rw [nextLine, if_pos g1]; exact g3
theorem go_back (m : Bool) (N : Nat) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (l o f g : List UInt8), l.length ≤ N → (coded m N l).length < n → Seg x i e (coded m N l ++ (f ++ 10 :: g)) → f = (if m then [61, 61, 61, 61] else [96]) →
    go n x (if m then 1 else 0) i e o = o ++ l := by
  have stop : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (o f g : List UInt8), 0 < n → Seg x i e (f ++ 10 :: g) → f = (if m then [61, 61, 61, 61] else [96]) → go n x (if m then 1 else 0) i e o = o := by
    intro n x i e o f g hn h hf
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [go, if_neg (by simp [h.pos (by simp)])]
    cases m
    · subst hf; have : rd x i = 96 := h.cons.2.1
      simp [this, show ((96 : UInt64) - 32) &&& 63 = 0 from rfl, show (64 : UInt64) &&& 63 = 0 from rfl]
    · subst hf; have : rd x i = 61 := h.cons.2.1
      simp [this]
  induction N with
  | zero => intro n x i e l o f g hl hn h hf; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rw [stop n x i e o f g (by omega) h hf]; simp
  | succ N ih =>
    intro n x i e l o f g hl hn h hf
    by_cases l0 : l = []
    · subst l0; rw [stop n x i e o f g (by omega) (h.of_eq rfl) hf]; simp
    · have lp := List.length_pos_iff.2 l0
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      rw [coded, if_neg l0] at h hn
      generalize hc : l.take 45 = c at *
      have cl : c.length ≤ 45 ∧ 0 < c.length := by rw [← hc]; simp; omega
      have c0 : c ≠ [] := List.length_pos_iff.1 cl.2
      have hd := List.take_append_drop 45 l; rw [hc] at hd
      have fl := fours_len m c
      have rest := fun n x i o hn h => ih n x i e (l.drop 45) o f g (by simp; omega) hn h hf
      cases m
      · -- the old way: the number of bytes is in front
        obtain ⟨j, e1, e2, e3⟩ := line_known (a := (c.length + 32).toUInt8 :: fours false c) (b := coded false N (l.drop 45) ++ (f ++ 10 :: g)) (h.of_eq (by simp)) (by
          simp only [List.mem_cons, not_or]; refine ⟨fun q => ?_, fours_10 _ _⟩
          have := congrArg UInt8.toNat q; simp [Nat.toUInt8] at this; omega)
        obtain ⟨g1, g2, g3, _⟩ := e2.cons
        have kn : (((c.length + 32).toUInt8.toUInt64 - 32) &&& 63).toNat = c.length := by
          have : (c.length + 32).toUInt8.toUInt64 = UInt64.ofNat (c.length + 32) := UInt64.toNat_inj.1 (by simp [Nat.toUInt8]; omega)
          rw [this]; have : ∀ k : Fin 46, ((UInt64.ofNat (k.val + 32) - 32) &&& 63).toNat = k.val := by decide
          exact this ⟨c.length, by omega⟩
        rw [go, if_neg (by simp [h.pos (by simp)])]
        simp only [Bool.false_eq_true, if_false, beq_self_eq_true, if_true, show ((0 : UInt64) == 1) = false from rfl, e1, g2]
        generalize ((c.length + 32).toUInt8.toUInt64 - 32) &&& 63 = k at *
        have k0 : ¬ (k == 0) = true := by simp; intro q; rw [q] at kn; simp at kn; omega
        have sz : ¬ j - (i + 1) < (k + 2) / 3 * 4 := by
          rw [lt64, g3.size, fl, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_add, kn]; simp only [UInt64.reduceToNat]; omega
        rw [if_neg k0, if_neg sz]
        have gb := groups_back false (len' x) x (i + 1) j k c o g3 kn (by have := g3.fuel; omega)
        simp only [Bool.false_eq_true, if_false] at gb rest
        rw [gb, rest n x _ _ (by simp at hn; omega) e3, List.append_assoc, hd]
      · -- base64: the length of the line and the `=` at its end
        obtain ⟨j, e1, e2, e3⟩ := line_known (a := fours true c) (b := coded true N (l.drop 45) ++ (f ++ 10 :: g)) (h.of_eq (by simp)) (fours_10 _ _)
        obtain ⟨⟨p, t, p1, p2⟩, u, y, z, u1, u2, u3⟩ := fours_ends c c0
        have r1 : rd x i = p.toUInt64 := (e2.of_eq p1).cons.2.1
        obtain ⟨_, r2, s1⟩ := Seg.snoc (l := u ++ [y]) (b := z) (e2.of_eq (by rw [u1]; simp))
        obtain ⟨_, r3, _⟩ := s1.snoc
        rw [show j - 1 - 1 = j - 2 from UInt64.toNat_inj.1 (by simp only [UInt64.toNat_sub, UInt64.reduceToNat]; omega)] at r3
        have js := e2.size; rw [fl] at js
        have big : ¬ j - i < 4 := by rw [lt64, js]; simp; omega
        have y1 : (y.toUInt64 = 61) = (c.length % 3 = 1) := by rw [eqn _ _ (by decide)]; exact propext u2
        have z1 : (z.toUInt64 = 61) = (c.length % 3 ≠ 0) := by rw [eqn _ _ (by decide)]; exact propext u3
        have pz : ¬ p.toUInt64 = 61 := by rw [eqn _ _ (by decide)]; exact p2
        rw [go, if_neg (by simp [h.pos (by simp)])]
        simp only [if_true, show ((1 : UInt64) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, if_false, e1, r1, r2, r3, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, pz, big, or_self, y1, z1]
        obtain ⟨k, hk, kn⟩ : ∃ k, ((j - i) / 4 * 3 - if c.length % 3 ≠ 0 then if c.length % 3 = 1 then 2 else 1 else 0) = k ∧ k.toNat = c.length := by
          refine ⟨_, rfl, ?_⟩
          have t1 : ((j - i) / 4 * 3).toNat = (c.length + 2) / 3 * 3 := by rw [UInt64.toNat_mul, UInt64.toNat_div, js]; simp only [UInt64.reduceToNat]; omega
          have t2 : (if c.length % 3 ≠ 0 then if c.length % 3 = 1 then 2 else 1 else 0 : UInt64).toNat = if c.length % 3 ≠ 0 then if c.length % 3 = 1 then 2 else 1 else 0 := by repeat (first | rfl | split)
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, t1, t2]; repeat (first | omega | split)), t1, t2]; repeat (first | omega | split)
        rw [hk]
        have k0 : ¬ k = 0 := by intro q; rw [q] at kn; simp at kn; omega
        have sz : ¬ j - i < (k + 2) / 3 * 4 := by
          rw [lt64, js, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_add, kn]; simp only [UInt64.reduceToNat]; omega
        rw [if_neg k0, if_neg sz]
        have gb := groups_back true (len' x) x i j k c o e2 kn (by have := e2.fuel; omega)
        simp only [if_true] at gb rest
        rw [gb, rest n x _ _ (by simp at hn; omega) e3, List.append_assoc, hd]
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
/-- what `uuencode` wrote comes back, from the place `a` of the block on -/
theorem start_back (b64 : Bool) (name inp : List UInt8) (hn : 10 ∉ name) {x : List UInt8} {a : UInt64} (hs : x.length < 2 ^ 32) (h : Seg x a (len x) (uu b64 name inp)) :
    start (len' x) x a (len x) = 0 :: inp := by
  obtain ⟨n, hnx⟩ : ∃ n, len' x = n + 1 := by
    have := h.le; have := h.2.1; have : 0 < (uu b64 name inp).length := by cases b64 <;> simp [uu, text]
    exact ⟨len' x - 1, by unfold len'; omega⟩
  have hx' : (uu b64 name inp).length ≤ x.length := by have := h.le; omega
  have hle := h.le
  have st : start (len' x) x a (len x) = start (n + 1) x a (len x) := by rw [hnx]
  have hne : uu b64 name inp ≠ [] := by cases b64 <;> simp [uu, text]
  rw [st, start, if_neg (by simp [h.pos hne])]
  cases b64
  · obtain ⟨j, e1, e2, e3⟩ := line_known (a := text "begin 644 " ++ name) (b := coded false inp.length inp ++ ([96] ++ 10 :: text "end\n")) (h.of_eq (by simp [uu, text])) (by simp [text, hn])
    have big : a + 6 < len x := by rw [lt64]; simp [uu, text] at hle ⊢; omega
    have l1 := lit_long 8 x a j 0x61622d6e69676562 _ e2 (by simp [text])
    have l2 := lit_long 8 x a j 0x206e69676562 _ e2 (by simp [text])
    rw [if_neg (Bool.eq_false_iff.1 (rfl : (unpack 8 0x61622d6e69676562).isPrefixOf (text "begin 644 " ++ name) = false))] at l1
    rw [if_pos (show (unpack 8 0x206e69676562).isPrefixOf (text "begin 644 " ++ name) = true from rfl)] at l2
    simp only [e1, l1, l2, big, show ((0 : UInt64) == 1) = false from rfl, decide_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, beq_self_eq_true, Bool.and_self, if_true]
    have e3l := e3.le; simp only [List.length_append] at e3l
    exact go_back false _ (len' x) x _ _ inp [0] _ _ (Nat.le_refl _) (by unfold len'; simp only [List.length_append, List.length_cons, List.length_nil] at e3l; omega) e3 rfl
  · obtain ⟨j, e1, e2, e3⟩ := line_known (a := text "begin-base64 644 " ++ name) (b := coded true inp.length inp ++ ([61, 61, 61, 61] ++ 10 :: [])) (h.of_eq (by simp [uu, text])) (by simp [text, hn])
    have big : a + 13 < len x := by rw [lt64]; simp [uu, text] at hle ⊢; omega
    obtain ⟨p, q1, q2⟩ := Seg.append (a := text "begin-ba") (b := text "se64 644 " ++ name) (e2.of_eq (by simp [text]))
    have hp : a + 8 = p := UInt64.toNat_inj.1 (by have := q1.le; simp [text] at this ⊢; omega)
    rw [← hp] at q2
    have l1 := lit_long 8 x a j 0x61622d6e69676562 _ e2 (by simp [text])
    have l2 := lit_long 8 x (a + 8) j 0x2034366573 _ q2 (by simp [text])
    rw [if_pos (show (unpack 8 0x61622d6e69676562).isPrefixOf (text "begin-base64 644 " ++ name) = true from rfl)] at l1
    rw [if_pos (show (unpack 8 0x2034366573).isPrefixOf (text "se64 644 " ++ name) = true from rfl)] at l2
    simp only [e1, l1, l2, big, decide_true, beq_self_eq_true, Bool.and_self, if_true]
    have e3l := e3.le; simp only [List.length_append] at e3l
    exact go_back true _ (len' x) x _ _ inp [0] _ _ (Nat.le_refl _) (by unfold len'; simp only [List.length_append, List.length_cons, List.length_nil] at e3l; omega) e3 rfl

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
