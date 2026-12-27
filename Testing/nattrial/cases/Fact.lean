/- factorial, fib (two calls), a structure with `Nat` fields, `Nat` input length -/
structure St where
  sum : Nat
  cnt : Nat
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n
def step (s : St) (b : Nat) : St := { s with sum := s.sum + b, cnt := s.cnt + 1 }
def b (n k : Nat) : UInt64 := (n / k).toUInt64
def m (x : List UInt8) : List UInt8 :=
  let s := step (step ⟨x.length, 3⟩ (rd x 0).toNat) 7
  let f := fact (rd x 1).toNat
  let g := fib ((rd x 2).toNat % 20)
  put (put (put (put (put (put [] (b f 1)) (b f (2^56))) (b f 256)) (b g 1)) (b (s.sum - 4) 1)) (b (s.cnt * s.sum) 3)
