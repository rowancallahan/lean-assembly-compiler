/- lines, words and bytes -/
def lines (x : List UInt8) : UInt64 :=
  match x with
  | [] => 0
  | b :: t => if b.toUInt64 == 10 then lines t + 1 else lines t

def words : List UInt8 → UInt64 → UInt64 → UInt64
  | [], _, n => n
  | b :: t, inw, n =>
    let c := b.toUInt64;
    if c ≤ 32 then words t 0 n
    else if inw == 1 then words t 1 n
    else words t 1 (n + 1)

def dec : Nat → UInt64 → Bytes → List UInt8
  | 0, _, o => o
  | n + 1, a, o => if a < 10 then put o (a + 48) else put (dec n (a / 10) o) (a % 10 + 48)

def m (x : List UInt8) : List UInt8 :=
  let a := dec 20 (lines x) [];
  let b := dec 20 (words x 0 0) (put a 32);
  dec 20 (len x) (put b 32)
