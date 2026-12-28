-- 1 if the text at i starts with the up to 8 characters packed in s, the first one lowest
def lit : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, s => 1
  | n + 1, x, i, s => if s == 0 then 1 else if rd x i == s &&& 255 then lit n x (i + 1) (s >>> 8) else 0
-- 1 if the argument at i is exactly the word packed in s (up to 7 characters)
def isArg : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, s => 0
  | n + 1, x, i, s => if rd x i != s &&& 255 then 0 else if s == 0 then 1 else isArg n x (i + 1) (s >>> 8)
