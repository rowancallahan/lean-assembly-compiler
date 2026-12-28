-- uses: Text Opts Chars
/-- 6 bits as a character: base64, or 32 more (96 for 0) -/
def sixChar (m : Bool) (n : Nat) : UInt8 :=
  if m then (text "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/").getD n 0 else if n = 0 then 96 else (n + 32).toUInt8
/-- three bytes are 24 bits, and those are four characters; what is missing at the end is 0, and in base64 `=` (61) -/
def four (m : Bool) (a b c : UInt8) : List UInt8 :=
  let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
  [sixChar m (n / 262144), sixChar m (n / 4096 % 64), sixChar m (n / 64 % 64), sixChar m (n % 64)]
def fours (m : Bool) : List UInt8 → List UInt8
  | [] => []
  | [a] => if m then (four m a 0 0).take 2 ++ [61, 61] else four m a 0 0
  | [a, b] => if m then (four m a b 0).take 3 ++ [61] else four m a b 0
  | a :: b :: c :: l => four m a b c ++ fours m l
/-- 45 bytes to a line; without -m the line starts with their number -/
def coded (m : Bool) : Nat → List UInt8 → List UInt8
  | 0, _ => []
  | n + 1, l => if l = [] then [] else (if m then [] else [((l.take 45).length + 32).toUInt8]) ++ fours m (l.take 45) ++ [10] ++ coded m n (l.drop 45)
/-- 109 is `m`. (The 0 .. in `coded`: at most so many lines) -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [109] [] [] args with
  | some (l, [name]) => (0, if has 109 l then text "begin-base64 644 " ++ name ++ [10] ++ coded true inp.length inp ++ text "====\n" else text "begin 644 " ++ name ++ [10] ++ coded false inp.length inp ++ text "`\nend\n")
  | _ => (1, [])
theorem six_eq (m : Bool) (c : UInt64) (h : c.toNat < 64) : (sixBits (if m then 1 else 0) c).toUInt8 = sixChar m c.toNat := by
  have key : ∀ (m : Bool) (k : Fin 64), (sixBits (if m then 1 else 0) (UInt64.ofNat k.val)).toUInt8 = sixChar m k.val := by decide
  have := key m ⟨c.toNat, h⟩; simpa using this
theorem say_eq (x : List UInt8) (n : Nat) : ∀ (s : UInt64) (o : List UInt8), say n x s o = o ++ unpack n s := by
  induction n with
  | zero => intro s o; simp [say, unpack]
  | succ n ih => intro s o; rw [say, unpack]; split
                 · simp
                 · rw [ih]; simp [put]
/-- one group; `p` and `q`: is there a second, a third byte -/
theorem group_eq (m : Bool) (a b c : UInt8) (p q : Bool) (hb : p = false → b = 0) (hc : q = false → c = 0) (o : List UInt8) :
    put (put (put (put o (sixBits (if m then 1 else 0) (a.toUInt64 / 4))) (sixBits (if m then 1 else 0) (a.toUInt64 % 4 * 16 + b.toUInt64 / 16)))
      (if m && !p then 61 else sixBits (if m then 1 else 0) (b.toUInt64 % 16 * 4 + c.toUInt64 / 64))) (if m && !q then 61 else sixBits (if m then 1 else 0) (c.toUInt64 % 64)) =
    o ++ ((four m a b c).take 2 ++ (if m && !p then [61] else [sixChar m ((a.toNat * 65536 + b.toNat * 256 + c.toNat) / 64 % 64)]) ++ (if m && !q then [61] else [sixChar m ((a.toNat * 65536 + b.toNat * 256 + c.toNat) % 64)])) := by
  have ha := a.toNat_lt; have hb' := b.toNat_lt; have hc' := c.toNat_lt
  have e1 : (a.toUInt64 / 4).toNat = (a.toNat * 65536 + b.toNat * 256 + c.toNat) / 262144 := by rw [UInt64.toNat_div]; simp; omega
  have e2 : (a.toUInt64 % 4 * 16 + b.toUInt64 / 16).toNat = (a.toNat * 65536 + b.toNat * 256 + c.toNat) / 4096 % 64 := by rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div]; simp; omega
  have e3 : (b.toUInt64 % 16 * 4 + c.toUInt64 / 64).toNat = (a.toNat * 65536 + b.toNat * 256 + c.toNat) / 64 % 64 := by rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div]; simp; omega
  have e4 : (c.toUInt64 % 64).toNat = (a.toNat * 65536 + b.toNat * 256 + c.toNat) % 64 := by rw [UInt64.toNat_mod]; simp; omega
  have s1 := six_eq m _ (show (a.toUInt64 / 4).toNat < 64 by omega); have s2 := six_eq m _ (show (a.toUInt64 % 4 * 16 + b.toUInt64 / 16).toNat < 64 by omega)
  have s3 := six_eq m _ (show (b.toUInt64 % 16 * 4 + c.toUInt64 / 64).toNat < 64 by omega); have s4 := six_eq m _ (show (c.toUInt64 % 64).toNat < 64 by omega)
  simp only [put, four, List.take, s1, s2, e1, e2]
  cases m && !p <;> cases m && !q <;> simp [s3, s4, e3, e4]
theorem groups_eq (m : Bool) (n : Nat) : ∀ (x : List UInt8) (i j : UInt64) (l o : List UInt8), Seg x i j l → l.length ≤ 3 * n → groups n x (if m then 1 else 0) i j o = o ++ fours m l := by
  induction n with
  | zero => intro x i j l o _ hn; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; simp [groups, fours]
  | succ n ih =>
    intro x i j l o h hn
    have hle := h.le
    match l, h, hn, hle with
    | [], h, _, _ => simp [groups, h.nil, fours]
    | [a], h, _, hle =>
      obtain ⟨g1, g2, g3, g4⟩ := h.cons
      have e : i + 1 = j := g3.nil_eq
      have i2 : ¬ i + 2 < j := by rw [lt64]; have : (i + 2).toNat = i.toNat + 2 := by rw [UInt64.toNat_add]; simp at hle ⊢; omega
                                  simp at hle; omega
      have i3 : ¬ i + 3 < j := by rw [lt64]; have : (i + 3).toNat = i.toNat + 3 := by rw [UInt64.toNat_add]; simp at hle ⊢; omega
                                  simp at hle; omega
      have i1 : ¬ i + 1 < j := g3.nil
      have := group_eq m a 0 0 false false (fun _ => rfl) (fun _ => rfl) o
      have fin : ∀ o, groups n x (if m then 1 else 0) (i + 3) j o = o := fun o => by cases n <;> simp [groups, i3]
      rw [groups, if_pos g1]; simp only [i1, i2, if_false, g2, fin, bit, decide_false]
      rw [show (0 : UInt64) = UInt8.toUInt64 0 from rfl]
      refine this.trans ?_
      cases m <;> simp [fours, four]
    | [a, b], h, _, hle =>
      obtain ⟨g1, g2, g3, g4⟩ := h.cons
      obtain ⟨k1, k2, k3, k4⟩ := g3.cons
      have e2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
      rw [e2] at k3
      have i3 : ¬ i + 3 < j := by rw [lt64]; have : (i + 3).toNat = i.toNat + 3 := by rw [UInt64.toNat_add]; simp at hle ⊢; omega
                                  simp at hle; omega
      have := group_eq m a b 0 true false (by simp) (fun _ => rfl) o
      have fin : ∀ o, groups n x (if m then 1 else 0) (i + 3) j o = o := fun o => by cases n <;> simp [groups, i3]
      rw [groups, if_pos g1]; simp only [k1, k3.nil, if_true, if_false, g2, k2, fin, bit, decide_false, decide_true]
      rw [show (0 : UInt64) = UInt8.toUInt64 0 from rfl]
      refine this.trans ?_
      cases m <;> simp [fours, four]
    | a :: b :: c :: l, h, hn, _ =>
      obtain ⟨g1, g2, g3, g4⟩ := h.cons
      obtain ⟨k1, k2, k3, k4⟩ := g3.cons
      have e2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
      have e3 : i + 2 + 1 = i + 3 := by rw [UInt64.add_assoc]; rfl
      rw [e2] at k3
      obtain ⟨n1, n2, n3, n4⟩ := k3.cons
      rw [e3] at n3
      have := group_eq m a b c true true (by simp) (by simp) o
      rw [groups, if_pos g1]; simp only [k1, n1, if_true, g2, k2, n2, bit, decide_true]
      rw [ih x _ j l _ n3 (by simp at hn; omega), this]
      cases m <;> simp [fours, four]
theorem go_eq (m : Bool) (N : Nat) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (l o : List UInt8), Seg x i e l → l.length ≤ n → l.length ≤ N → go n x (if m then 1 else 0) i e o = o ++ coded m N l := by
  induction N with
  | zero => intro n x i e l o h _ hN; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; cases n <;> simp [go, h.nil, coded]
  | succ N ih =>
    intro n x i e l o h hn hN
    by_cases h0 : l = []
    · subst h0; cases n <;> simp [go, h.nil, coded]
    · have hp := List.length_pos_iff.2 h0
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le hp hn))
      have hle := h.le
      have hs := h.size
      obtain ⟨j, j1, j2⟩ := (h.of_eq (List.take_append_drop 45 l).symm).append
      have hj1 := j1.le; simp only [List.length_take] at hj1
      have hj : (if e - i < 45 then e else i + 45) = j := by
        apply UInt64.toNat_inj.1; split <;> rename_i q <;> rw [lt64, hs] at q <;> simp at q
        · omega
        · rw [UInt64.toNat_add]; simp; omega
      have hc : (j - i + 32).toUInt8 = ((l.take 45).length + 32).toUInt8 := by
        apply UInt8.toNat_inj.1; rw [UInt64.toNat_toUInt8, UInt64.toNat_add, j1.size]; simp [Nat.toUInt8]
      rw [go, if_pos (h.pos h0), coded, if_neg h0]
      simp only [hj, bit, groups_eq m 15 x i j _ _ j1 (by simp; omega)]
      rw [ih n x j e _ _ j2 (by simp; omega) (by simp; omega)]
      cases m <;> simp [put, hc]
theorem uuencode_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := fun q => opt_eq (f := 0x6d) (w := 0) (F := [109]) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hi := stdin_at hf h
  generalize block args fs inp = x at *
  have h0 := op 0
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h0
  rw [m, spec]
  match ho : options [109] [] [] args with
  | none => rw [ho] at h0; have h0 : (optOf x 0x6d 0 0).ops = 0 := h0; rw [if_pos (by simp [h0])]; rfl
  | some (l, []) => rw [ho] at h0; rw [if_pos (by simp [(ops_end h0.2.1).2 rfl])]; rfl
  | some (l, p :: q :: ws) =>
    rw [ho] at h0; obtain ⟨k0, k1, k2, _⟩ := h0
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 p (by simp))
    rw [if_neg (by simp [k0]; rw [ops_end k1]; simp), if_pos (by simp; rw [ops_end g3]; simp)]; rfl
  | some (l, [p]) =>
    rw [ho] at h0 op; obtain ⟨k0, k1, k2, _⟩ := h0
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 p (by simp))
    have f1 : (optOf x 0x6d 0 109).val = 0 ↔ _ := (op 109).given
    rw [if_neg (by simp [k0]; rw [ops_end k1]; simp), if_neg (by simp [g3.nil_eq])]
    have e0 := fun o => go_eq false inp.length (len' x) x _ _ inp o hi hi.fuel (Nat.le_refl _)
    have e1 := fun o => go_eq true inp.length (len' x) x _ _ inp o hi hi.fuel (Nat.le_refl _)
    simp only [Bool.false_eq_true, if_false, if_true] at e0 e1
    have t1 : unpack 8 0x206e69676562 ++ unpack 8 0x20343436 = text "begin 644 " := by decide
    have t2 : unpack 8 0x2d6e69676562 ++ (unpack 8 0x20343665736162 ++ unpack 8 0x20343436) = text "begin-base64 644 " := by decide
    have t3 : unpack 8 0x0a646e650a60 = text "`\nend\n" := by decide
    have t4 : unpack 8 0x0a3d3d3d3d = text "====\n" := by decide
    cases hv : valueOf 109 l with
    | none => rw [if_pos (by simp [f1.2 hv])]; simp only [say_eq, copy_all g1, e0, t3, put_eq, List.append_assoc, List.nil_append, has, hv, Option.isSome_none, Bool.false_eq_true, if_false]
              rw [← t1]; simp
    | some a =>
      have : ¬ (optOf x 0x6d 0 109).val = 0 := fun q => by simp [f1.1 q] at hv
      rw [if_neg (by simpa using this)]; simp only [say_eq, copy_all g1, e1, t4, put_eq, List.append_assoc, List.nil_append, has, hv, Option.isSome_some, if_true]
      rw [← t2]; simp
