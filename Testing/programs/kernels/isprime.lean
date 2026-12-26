-- isprime: Deterministic Miller-Rabin for a 64-bit number (8 bytes LE): one byte, 1 = prime.
-- lib: math
-- wanted: #6 list literal of bases (a `match`); #3 `&&`, `||` (the (d, s) split as a pair result compiles: natural/isprime_tuple)
-- case (hex): 00 00 00 00 00 00 00 00 -> 00
-- case (hex): 01 00 00 00 00 00 00 00 -> 00
-- case (hex): 02 00 00 00 00 00 00 00 -> 01
-- case (hex): 25 00 00 00 00 00 00 00 -> 01
-- case (hex): 31 02 00 00 00 00 00 00 -> 00
-- case (hex): ef 1e 00 00 00 00 00 00 -> 01
-- case (hex): c7 7d a1 bf 00 00 00 00 -> 00
-- case (hex): ff ff ff ff ff ff ff 1f -> 01
-- case (hex): c5 ff ff ff ff ff ff ff -> 01
-- case (hex): ff ff ff ff ff ff ff ff -> 00
-- case (hex): fb f9 9a 4f 27 91 15 35 -> 00
-- case (hex): 01 00 00 00 ff ff ff 3f -> 00
def odd : Nat → UInt64 → UInt64
  | 0, d => d
  | n + 1, d => if (d &&& 1) == 1 then d else odd n (d >>> 1)
def tz : Nat → UInt64 → UInt64 → UInt64
  | 0, d, s => s
  | n + 1, d, s => if (d &&& 1) == 1 then s else tz n (d >>> 1) (s + 1)
def sq : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, y, p, r => 0
  | n + 1, y, p, r => if r == 0 then 0 else if y == p - 1 then 1 else sq n (umulmod y y p) p (r - 1)
def wit (a p : UInt64) : UInt64 :=
  let y := upowmod a (odd 64 (p - 1)) p;
  if y == 1 then 1 else sq 64 y p (tz 64 (p - 1) 0)
def base (i : UInt64) : UInt64 :=
  match i with
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 13
  | 6 => 17
  | 7 => 19
  | 8 => 23
  | 9 => 29
  | 10 => 31
  | _ => 37
def mr : Nat → UInt64 → UInt64 → UInt64
  | 0, i, p => 1
  | n + 1, i, p =>
    if p == base i then 1 else if p % base i == 0 then 0 else if wit (base i) p == 1 then mr n (i + 1) p else 0
def r8 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => r8 n x (i - 1) ((a <<< 8) ||| rd x i)
def m (x : List UInt8) : List UInt8 :=
  let p := r8 8 x 7 0;
  if p < 2 then put [] 0 else put [] (mr 12 0 p)
