-- append the up to 8 characters packed in s
def say : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, o => o
  | n + 1, x, s, o => if s == 0 then o else say n x (s >>> 8) (put o (s &&& 255))
