/- CRC-32, bit by bit, in a hexadecimal line -/
def bits : Nat → UInt64 → UInt64
  | 0, c => c
  | n + 1, c => bits n (if c &&& 1 == 1 then (c >>> 1) ^^^ 0xEDB88320 else c >>> 1)

def crc : List UInt8 → UInt64 → UInt64
  | b :: rest, c => crc rest (bits 8 (c ^^^ b.toUInt64))
  | [], c => c ^^^ 0xFFFFFFFF

def dig (d : UInt64) : UInt64 := if d < 10 then d + 48 else d + 87

def hex : Nat → UInt64 → Bytes → List UInt8
  | 0, _, o => o
  | n + 1, c, o => hex n (c <<< 4) (put o (dig ((c >>> 28) &&& 15)))

def m (x : List UInt8) : List UInt8 := put (hex 8 (crc x 0xFFFFFFFF) []) 10
