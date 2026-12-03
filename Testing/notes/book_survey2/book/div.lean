def div (n k : Nat) : Nat :=
  if n < k then 0 else Nat.succ (div (n - k) k)
