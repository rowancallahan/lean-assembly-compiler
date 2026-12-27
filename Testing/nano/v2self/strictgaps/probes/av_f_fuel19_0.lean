def r (x : List UInt8) (i : UInt64) : UInt64 :=
  rd x i ||| (rd x (i + 1) <<< 8) ||| (rd x (i + 2) <<< 16) ||| (rd x (i + 3) <<< 24) ||| (rd x (i + 4) <<< 32) ||| (rd x (i + 5) <<< 40) ||| (rd x (i + 6) <<< 48) ||| (rd x (i + 7) <<< 56)

def g (a b c : UInt64) : UInt64 :=
  if (c ^^^ 8) == b then
    (c) * (c)
  else
    let v1 : UInt64 := a &&& a;
    match 9223372036854775808 with
    | 7 =>
        v1
    | 1 => c
    | 256 => b
    | 2 => b
    | _ => v1

def f2 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | n + 1, x, i, s => f2 n x (i + 1) 63
  | 0, x, i, s => s

def w (x : List UInt8) (v : UInt64) : List UInt8 :=
  put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)

def m (x : List UInt8) : List UInt8 := w x (g (r x 0) (r x 8) (f2 (len' x) x 0 (r x 16)))
