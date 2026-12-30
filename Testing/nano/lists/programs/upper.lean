/- letters to upper case, with the output in an accumulator -/
def up (c : UInt64) : UInt64 := if 96 < c then (if c < 123 then c - 32 else c) else c

def go (x : List UInt8) (o : List UInt8) : List UInt8 :=
  match x with
  | [] => o
  | b :: t => go t (put o (up b.toUInt64))

def m (x : List UInt8) : List UInt8 := go x []
