/- the rest of the list handed to another definition: the length of the longest run of a byte that is followed by more than n bytes -/
def more : List UInt8 → UInt64 → UInt64
  | [], n => 0
  | _ :: t, n => if n == 0 then 1 else more t (n - 1)

def run : List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | [], _, _, best => best
  | b :: t, last, k, best =>
    let j := if b.toUInt64 == last then k + 1 else 1;
    if more t 5 == 1 then run t b.toUInt64 j (if best < j then j else best) else best

def m (x : List UInt8) : List UInt8 := put [] (run x 256 0 0)
