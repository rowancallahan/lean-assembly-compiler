-- The stored equations Bridge/Bridge/GenLenN.lean reads about nano's prelude `len'`, proved in Lean (they hold for
-- every argument). Check: lean Testing/denotes_real/LenNFacts.lean
def len' (xs : List UInt8) : Nat := xs.length
theorem lenN_nil : len' [] = 0 := rfl
theorem lenN_cons : ∀ (a : UInt8) (l : List UInt8), len' (a :: l) = len' l + 1 := fun _ _ => rfl
#print axioms lenN_cons
