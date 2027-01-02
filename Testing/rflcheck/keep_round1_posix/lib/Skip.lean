-- the place after k lines, or e
def skipLines : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, k => i
  | n + 1, x, i, e, k => if k == 0 then i else if i < e then skipLines n x (i + 1) e (if rd x i == 10 then k - 1 else k) else i
-- the place after k bytes, or e
def skipBytes (i e k : UInt64) : UInt64 := if k < e - i then i + k else e
