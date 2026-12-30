/- Bytes.lean: a PROPOSAL (Testing/notes/TREES.md, 5; nothing is decided, see MUST_FIX_TYPE_ENCODING.md): how a structure, an enum and a tree would be written as bytes.
`enc_inj`: two different trees never give the same bytes, and one can see where the bytes of a tree end. -/
abbrev Bytes := List UInt8
def u64 (n : UInt64) : Bytes := [n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8, (n >>> 32).toUInt8, (n >>> 40).toUInt8, (n >>> 48).toUInt8, (n >>> 56).toUInt8]
structure Pt where (x y : UInt64)
inductive Colour where | red | green
inductive Expr where | num (n : UInt64) | add (a b : Expr)
def Pt.enc (p : Pt) : Bytes := u64 p.x ++ u64 p.y
def Colour.enc : Colour → Bytes | .red => [0] | .green => [1]
def Expr.enc : Expr → Bytes | .num n => 0 :: u64 n | .add a b => 1 :: a.enc ++ b.enc
theorem u64_inj (a b : UInt64) (h : u64 a = u64 b) : a = b := by
  simp only [u64, List.cons.injEq, and_true, ← UInt8.toNat_inj, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow] at h
  rw [← UInt64.toNat_inj]; have := a.toNat_lt; have := b.toNat_lt; omega
theorem Expr.enc_inj (a : Expr) : ∀ (b : Expr) (r s : Bytes), a.enc ++ r = b.enc ++ s → a = b ∧ r = s := by
  induction a with
  | num n => intro b r s h; cases b with
    | num k => simp only [enc, List.cons_append, List.cons.injEq, true_and] at h
               have := List.append_inj h (by simp [u64]); exact ⟨by rw [u64_inj _ _ this.1], this.2⟩
    | add => simp [enc] at h
  | add x y hx hy => intro b r s h; cases b with
    | num => simp [enc] at h
    | add x' y' => simp only [enc, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
                   obtain ⟨h1, h⟩ := hx _ _ _ h; obtain ⟨h2, h⟩ := hy _ _ _ h; exact ⟨by rw [h1, h2], h⟩
#guard (Expr.add (.num 2) (.num 3)).enc.length == 19
#print axioms Expr.enc_inj
