def r (x : List UInt8) (i : UInt64) : UInt64 :=
  rd x i ||| (rd x (i + 1) <<< 8) ||| (rd x (i + 2) <<< 16) ||| (rd x (i + 3) <<< 24) ||| (rd x (i + 4) <<< 32) ||| (rd x (i + 5) <<< 40) ||| (rd x (i + 6) <<< 48) ||| (rd x (i + 7) <<< 56)

def h1 (a : UInt64) : UInt64 :=
  match a with
    | 3 => (if a == a then 2 else a)
    | p1 => match 1 with
        | 7 => 256
        | 18446744073709551615 => a
        | 1 => 9223372036854775808
        | p2 => a

def g (a b c : UInt64) : UInt64 :=
  have v3 :=
      let v4 : UInt64 := b / 18446744073709551615; if v4 < v4 then v4 else a * c;
  c ^^^ (if v3 == 65 then c else 64)

def f2 : Nat -> List UInt8 -> UInt64 -> UInt64 -> UInt64
  | 0, x, i, s => s
  | n + 1, x, i, s => f2 n x (i + 1) (h1 (s))

def w (x : List UInt8) (v : UInt64) : List UInt8 :=
  put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)

def m (x : List UInt8) : List UInt8 := w x (g (r x 0) (r x 8) (f2 (len' x) x 0 (r x 16)))
