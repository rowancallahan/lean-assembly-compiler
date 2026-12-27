mutual
def e : Nat → UInt64 → UInt64
  | 0, a => a
  | n + 1, a => o n (a + 1)
def o : Nat → UInt64 → UInt64
  | 0, a => a * 2
  | n + 1, a => e n (a * 3)
end
def m (s : List UInt8) : List UInt8 := put [] (e 5 (rd s 0))
