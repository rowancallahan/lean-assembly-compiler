-- uses: Chars
theorem say_eq (x : List UInt8) (n : Nat) : ∀ (s : UInt64) (o : List UInt8), say n x s o = o ++ unpack n s := by
  induction n with
  | zero => intro s o; simp [say, unpack]
  | succ n ih => intro s o; rw [say, unpack]; split
                 · simp
                 · rw [ih]; simp [put]
