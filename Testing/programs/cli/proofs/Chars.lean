/-- a word as bytes -/
def text (s : String) : List UInt8 := s.toList.map fun c => c.toNat.toUInt8
/-- the characters packed in a number, the lowest first -/
def unpack : Nat → UInt64 → List UInt8
  | 0, _ => []
  | n + 1, s => if s == 0 then [] else (s &&& 255).toUInt8 :: unpack n (s >>> 8)
