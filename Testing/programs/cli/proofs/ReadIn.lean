/-! ## lib/ReadIn is lib/Read
The text stands in the buffer h; the list of its low bytes is what lib/Read would read. -/
def bytesOf (h : Buf) : List UInt8 := h.map (·.toUInt8)
theorem low8_eq (h : Buf) (i : UInt64) : low8 h i = rd (bytesOf h) i := by
  rw [low8, rd, bytesOf, show bget h i = h.getD i.toNat 0 from rfl, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h[i.toNat]? with
  | none => rfl
  | some v => show v &&& 255 = v.toUInt8.toUInt64; rw [← UInt64.toNat_inj]; simp [Nat.and_two_pow_sub_one_eq_mod v.toNat 8, show (255 : Nat) = 2 ^ 8 - 1 from rfl]
theorem litIn_eq (h : Buf) (n : Nat) : ∀ i s, litIn n h i s = lit n (bytesOf h) i s := by
  induction n with
  | zero => intro i s; rfl
  | succ n ih => intro i s; rw [litIn, lit, low8_eq, ih]
theorem classIn_eq (h : Buf) (i : UInt64) : classIn h i = classAt (bytesOf h) i := by simp only [classIn, classAt, litIn_eq]
theorem elemIn_eq (h : Buf) (g i e : UInt64) : elemIn h g i e = elem (bytesOf h) g i e := by simp only [elemIn, elem, low8_eq]
theorem itemsIn_eq (h : Buf) (g f s e : UInt64) (n : Nat) : ∀ i b, itemsIn n h g f s i e b = items n (bytesOf h) g f s i e b := by
  induction n with
  | zero => intro i b; rfl
  | succ n ih => intro i b; simp only [itemsIn, items, low8_eq, classIn_eq, elemIn_eq, ih]
theorem digitsIn_eq (h : Buf) (e : UInt64) (n : Nat) : ∀ i a, digitsIn n h i e a = digits1 n (bytesOf h) i e a := by
  induction n with
  | zero => intro i a; rfl
  | succ n ih => intro i a; simp only [digitsIn, digits1, low8_eq, ih]
variable {h : Buf} (hl : h.length = 2000000)
include hl
theorem fuel_eq : 2000000 = len' (bytesOf h) := by rw [len', bytesOf, List.length_map, hl]
theorem timesIn_eq (k i e : UInt64) : timesIn h k i e = times (bytesOf h) k i e := by simp only [timesIn, times, timesEndIn, timesEnd, low8_eq, digitsIn_eq, ← fuel_eq hl]
theorem oneSignIn_eq (k w d s i e : UInt64) : oneSignIn h k w d s i e = oneSign (bytesOf h) k w d s i e := by simp only [oneSignIn, oneSign, low8_eq, timesIn_eq hl]
theorem signIn_eq (k w d s i e : UInt64) : signIn h k w d s i e = sign (bytesOf h) k w d s i e := by simp only [signIn, sign, low8_eq, oneSignIn_eq hl]
theorem atomIn_eq (w f t a c to e : UInt64) (b : Buf) : atomIn h w f t a c to e b = atom (bytesOf h) w f t a c to e b := by simp only [atomIn, atom, itemsIn_eq, ← fuel_eq hl]
theorem readsIn_eq (k w f z e : UInt64) (n : Nat) : ∀ d s p q i b, readsIn n h k w f z d s p q i e b = reads n (bytesOf h) k w f z d s p q i e b := by
  induction n with
  | zero => intro d s p q i b; rfl
  | succ n ih => intro d s p q i b; simp only [readsIn, reads, signIn_eq hl, atomIn_eq hl, ih]
omit hl
