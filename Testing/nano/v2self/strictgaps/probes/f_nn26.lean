def r (x : List UInt8) (i : UInt64) : UInt64 :=
  rd x i ||| (rd x (i + 1) <<< 8) ||| (rd x (i + 2) <<< 16) ||| (rd x (i + 3) <<< 24) ||| (rd x (i + 4) <<< 32) ||| (rd x (i + 5) <<< 40) ||| (rd x (i + 6) <<< 48) ||| (rd x (i + 7) <<< 56)

def h1 (a b : UInt64) : UInt64 :=
  have v1 := a;
  if a == a then a else 2 / 0

def h2 (a : UInt64) : UInt64 :=
  have v2 := 64;
  match v2 with
    | 18446744073709551615 =>
        v2 - a
    | 255 => a
    | 2 =>
        v2 &&& v2 * 1 + v2
    | _ =>
        a % 0

def g (a b c : UInt64) : UInt64 :=
  have v3 := (if c < 31 then a else c) - 3 + 4294967296 ^^^ b;
  match v3 with
  | 3 => (a)
  | 0 => (h1 4294967296 c)
  | _ => b ^^^ v3

def f2 : Nat -> List UInt8 -> UInt64 -> UInt64 -> UInt64
  | 0, x, i, s => s
  | n + 1, x, i, s => f2 n x (i + 1) s

def w (x : List UInt8) (v : UInt64) : List UInt8 :=
  put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)

def m (x : List UInt8) : List UInt8 := w x (g (r x 0) (r x 8) (f2 (len' x) x 0 (r x 16)))
