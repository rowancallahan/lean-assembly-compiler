/-! ## What a keyboard means -/
/-- The keys of an American keyboard: number of the first one, the characters from there on, the same with shift. -/
def table : List (Nat × String × String) := [
  (0x01, "\x1b", "\x1b"), (0x02, "1234567890-=", "!@#$%^&*()_+"), (0x0E, "\x08\t", "\x08\t"),
  (0x10, "qwertyuiop[]", "QWERTYUIOP{}"), (0x1C, "\r", "\r"),
  (0x1E, "asdfghjkl;'`", "ASDFGHJKL:\"~"), (0x2B, "\\zxcvbnm,./", "|ZXCVBNM<>?"),
  (0x37, "*", "*"), (0x39, " ", " "), (0x47, "789-456+1230.", "789-456+1230."), (0x56, "\\", "|")]
structure Keys where (lshift rshift lctrl rctrl caps capsDown : Bool) (pre : Fin 4)      -- pre: 1 after E0; 2, 3: inside the pause key's E1 1D 45
/-- the character of key `c` -/
def char (c : Nat) (shift caps ctrl : Bool) : Option UInt8 :=
  (table.find? fun k => k.1 ≤ c && c < k.1 + k.2.1.length).map fun k =>
    let a := k.2.1.toList.getD (c - k.1) ' '
    let b := k.2.2.toList.getD (c - k.1) ' '
    if a.isLower then (if ctrl then a.toUInt8 - 96 else if shift != caps then b.toUInt8 else a.toUInt8) else if shift then b.toUInt8 else a.toUInt8
/-- one byte from the keyboard changes the state. 0x80 more than a key's number: it is let go. -/
def next (s : Keys) (c : Nat) : Keys :=
  match s.pre with
  | 0 => match c with
    | 0xE0 => {s with pre := 1} | 0xE1 => {s with pre := 2}
    | 0x2A => {s with lshift := true} | 0xAA => {s with lshift := false}
    | 0x36 => {s with rshift := true} | 0xB6 => {s with rshift := false}
    | 0x1D => {s with lctrl := true} | 0x9D => {s with lctrl := false}
    | 0x3A => if s.capsDown then s else {s with caps := !s.caps, capsDown := true}      -- a key that is held repeats: caps lock switches once
    | 0xBA => {s with capsDown := false}
    | _ => s
  | 1 => match c with
    | 0x1D => {s with rctrl := true, pre := 0} | 0x9D => {s with rctrl := false, pre := 0}
    | _ => {s with pre := 0}
  | 2 => {s with pre := 3}
  | 3 => {s with pre := 0}
/-- and gives a character, or none. After E0: enter and / of the number block; the arrows and the like give nothing. -/
def out (s : Keys) (c : Nat) : Option UInt8 :=
  match s.pre with
  | 0 => if c < 0x80 then char c (s.lshift || s.rshift) s.caps (s.lctrl || s.rctrl) else none
  | 1 => if c = 0x1C then some 13 else if c = 0x35 then some 47 else none
  | _ => none
/-- the state after all bytes, and the characters -/
def typed (s : Keys) : List UInt8 → Keys × List UInt8
  | [] => (s, [])
  | c :: t => ((typed (next s c.toNat) t).1, (out s c.toNat).toList ++ (typed (next s c.toNat) t).2)
/-- the state as a byte -/
def byte (s : Keys) : UInt8 := .ofNat (s.lshift.toNat + 2 * s.rshift.toNat + 4 * s.lctrl.toNat + 8 * s.rctrl.toNat + 16 * s.caps.toNat + 32 * s.capsDown.toNat + 64 * s.pre)

theorem char_eq : ∀ (c : Fin 128) (a l t : Bool), (chr (UInt8.ofNat c).toUInt64 a.toNat.toUInt64 l.toNat.toUInt64 t.toNat.toUInt64) = ((char c a l t).getD 0).toUInt64 := by decide
theorem char_nz : ∀ (c : Fin 128) (a l t : Bool), char c a l t ≠ some 0 := by decide

/-! ## The program does that -/
def marks : List Nat := [0xE0, 0xE1, 0x2A, 0xAA, 0x36, 0xB6, 0x1D, 0x9D, 0x3A, 0xBA]
theorem st_marks : ∀ c ∈ marks, ∀ (a b d e f g : Bool) (p : Fin 4), st (byte ⟨a, b, d, e, f, g, p⟩).toUInt64 (UInt8.ofNat c).toUInt64 = (byte (next ⟨a, b, d, e, f, g, p⟩ c)).toUInt64 := by decide +kernel
theorem bits : ∀ (a b d e f g : Bool) (p : Fin 4), let s := (byte ⟨a, b, d, e, f, g, p⟩).toUInt64; s >>> 6 = UInt64.ofNat p ∧ s &&& 63 = (byte ⟨a, b, d, e, f, g, 0⟩).toUInt64 ∧ (p = 2 → s ||| 64 = (byte ⟨a, b, d, e, f, g, 3⟩).toUInt64) ∧
    (if s &&& 3 == 0 then 0 else 1) = (a || b).toNat.toUInt64 ∧ (if s &&& 12 == 0 then 0 else 1) = (d || e).toNat.toUInt64 ∧ s >>> 4 &&& 1 = f.toNat.toUInt64 := by decide +kernel
theorem not_mark (c : UInt8) (h : c.toNat ∉ marks) : (∀ k ∈ marks, c.toNat ≠ k) ∧ ∀ k ∈ ([0xE0, 0xE1, 0x2A, 0xAA, 0x36, 0xB6, 0x1D, 0x9D, 0x3A, 0xBA] : List UInt64), (c.toUInt64 == k) = false :=
  ⟨fun k hk q => h (q ▸ hk), fun k hk => beq_eq_false_iff_ne.2 fun q => h (by
    have := (by decide : ∀ k ∈ ([0xE0, 0xE1, 0x2A, 0xAA, 0x36, 0xB6, 0x1D, 0x9D, 0x3A, 0xBA] : List UInt64), k.toNat ∈ marks) k hk
    rwa [← q, UInt8.toNat_toUInt64] at this)⟩
theorem st_eq (s : Keys) (c : UInt8) : st (byte s).toUInt64 c.toUInt64 = (byte (next s c.toNat)).toUInt64 := by
  obtain ⟨a, b, d, e, f, g, p⟩ := s
  by_cases h : c.toNat ∈ marks
  · have := st_marks _ h a b d e f g p; rwa [UInt8.ofNat_toNat] at this
  · obtain ⟨n, k⟩ := not_mark c h
    simp only [marks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at n k
    obtain ⟨h1, h2, h3, -⟩ := bits a b d e f g p
    rw [st, h1, h2]
    obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := k
    rw [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9]
    match p with
    | 0 =>
      have : next ⟨a, b, d, e, f, g, 0⟩ c.toNat = ⟨a, b, d, e, f, g, 0⟩ := by unfold next; dsimp only; split <;> first | omega | rfl
      rw [this]; rfl
    | 1 =>
      have : next ⟨a, b, d, e, f, g, 1⟩ c.toNat = ⟨a, b, d, e, f, g, 0⟩ := by unfold next; dsimp only; split <;> first | omega | rfl
      rw [this]; rfl
    | 2 => exact h3 rfl
    | 3 => rfl
theorem ch_eq (s : Keys) (c : UInt8) : ch (byte s).toUInt64 c.toUInt64 = ((out s c.toNat).getD 0).toUInt64 := by
  obtain ⟨a, b, d, e, f, g, p⟩ := s
  obtain ⟨h1, -, -, h4, h5, h6⟩ := bits a b d e f g p
  rw [ch, h1, h4, h5, h6]
  match p with
  | 0 =>
    have q : c.toUInt64 < 128 ↔ c.toNat < 0x80 := by rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]; rfl
    show (if c.toUInt64 < 128 then chr c.toUInt64 (a || b).toNat.toUInt64 f.toNat.toUInt64 (d || e).toNat.toUInt64 else 0) = ((if c.toNat < 0x80 then char c.toNat (a || b) f (d || e) else none).getD 0).toUInt64
    by_cases h : c.toNat < 0x80
    · rw [if_pos (q.2 h), if_pos h]; have := char_eq ⟨c.toNat, h⟩ (a || b) f (d || e); rwa [UInt8.ofNat_toNat] at this
    · rw [if_neg (fun k => h (q.1 k)), if_neg h]; rfl
  | 1 => exact (by decide : ∀ c : Fin 256, (if (UInt8.ofFin c).toUInt64 == 28 then 13 else if (UInt8.ofFin c).toUInt64 == 53 then 47 else 0) = ((if c.val = 0x1C then some 13 else if c.val = 0x35 then some 47 else none).getD (0 : UInt8)).toUInt64) c.toFin
  | 2 => rfl
  | 3 => rfl
theorem out_nz (s : Keys) (c : Nat) : out s c ≠ some 0 := by
  unfold out; split
  · split
    · exact char_nz ⟨c, by assumption⟩ _ _ _
    · simp
  · split
    · simp
    · split <;> simp
  · simp
theorem go_eq (n : Nat) (x : List UInt8) (hx : x.length < 2 ^ 64) : ∀ (i : UInt64) (s : Keys) (o : List UInt8), i.toNat ≤ x.length → x.length ≤ i.toNat + n →
    go n x i (byte s).toUInt64 o = o ++ (typed s (x.drop i.toNat)).2 ++ [byte (typed s (x.drop i.toNat)).1] := by
  induction n with
  | zero => intro i s o h1 h2; rw [go, List.drop_eq_nil_of_le (by omega), typed, put, u8]; simp
  | succ n ih =>
    intro i s o h1 h2
    rw [go]
    by_cases h : i.toNat < x.length
    · have e := suc x i h hx
      rw [if_pos ((lt_len x i hx).2 h), rd_at x i h, drop_at x i h hx, st_eq, ch_eq, typed, ih _ _ _ (by omega) (by omega), ih _ _ _ (by omega) (by omega)]
      have nz := out_nz s x[i.toNat].toNat
      cases k : out s x[i.toNat].toNat with
      | none => simp
      | some b =>
        have : (b.toUInt64 == 0) = false := beq_eq_false_iff_ne.2 fun q => nz (by rw [k, (u64_eq b 0).1 q])
        simp [this, put]
    · rw [if_neg (fun q => h ((lt_len x i hx).1 q)), List.drop_eq_nil_of_le (by omega), typed, put, u8]; simp
/-- **What comes out is what was typed:** for every state and every scan codes, the characters of `typed` and then the new state. -/
theorem keys_typed (s : Keys) (l : List UInt8) (h : l.length < 2 ^ 32) : m (byte s :: l) = (typed s l).2 ++ [byte (typed s l).1] := by
  have := go_eq (len' (byte s :: l)) (byte s :: l) (by simp; omega) 1 s [] (by simp) (by simp [len'])
  rw [m]; exact this
/-- Every byte is a state, so `keys_typed` speaks about every input that is not empty. -/
theorem byte_state : ∀ b : Fin 256, ∃ s, byte s = UInt8.ofFin b := fun b =>
  ⟨⟨b.val.testBit 0, b.val.testBit 1, b.val.testBit 2, b.val.testBit 3, b.val.testBit 4, b.val.testBit 5, ⟨b.val / 64, by omega⟩⟩, by revert b; decide +kernel⟩
