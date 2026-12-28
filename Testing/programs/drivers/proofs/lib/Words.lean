/-! Numbers of 8 bytes, the low byte first: in memory, and as the programs write them with their `p8`. -/
/-- 8 bytes of memory, the low one first -/
def word (mem : Nat → UInt8) (a : Nat) : Nat := (List.range 8).foldr (fun i n => (mem (a + i)).toNat + 256 * n) 0
def bit (n e : Nat) : Bool := e / 2 ^ n % 2 = 1
def le8 (a : Nat) : List UInt8 := [.ofNat a, .ofNat (a / 2 ^ 8), .ofNat (a / 2 ^ 16), .ofNat (a / 2 ^ 24), .ofNat (a / 2 ^ 32), .ofNat (a / 2 ^ 40), .ofNat (a / 2 ^ 48), .ofNat (a / 2 ^ 56)]
theorem p8_eq (x o : List UInt8) (a : UInt64) : p8 x o a = o ++ le8 a.toNat := by
  have k : ∀ s : UInt64, s.toNat < 64 → (a >>> s).toUInt8 = UInt8.ofNat (a.toNat / 2 ^ s.toNat) := fun s hs => by
    apply UInt8.toNat_inj.1; rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']
  have k0 : a.toUInt8 = UInt8.ofNat a.toNat := by apply UInt8.toNat_inj.1; simp
  simp only [p8, put, le8, List.append_assoc, List.cons_append, List.nil_append, k0]
  rw [k 56 (by decide), k 48 (by decide), k 40 (by decide), k 32 (by decide), k 24 (by decide), k 16 (by decide), k 8 (by decide)]; rfl
theorem word_le8 (mem : Nat → UInt8) (q a : Nat) (l : a < 2 ^ 64) (e : ∀ j < 8, mem (q + j) = (le8 a).getD j 0) : word mem q = a := by
  simp only [word, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldr_cons, List.foldr_nil, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide),
    le8, List.getD_cons_zero, List.getD_cons_succ, UInt8.toNat_ofNat']
  omega
