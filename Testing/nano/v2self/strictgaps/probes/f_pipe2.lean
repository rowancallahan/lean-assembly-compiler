def r (x : List UInt8) (i : UInt64) : UInt64 :=
  rd x i ||| (rd x (i + 1) <<< 8) ||| (rd x (i + 2) <<< 16) ||| (rd x (i + 3) <<< 24) ||| (rd x (i + 4) <<< 32) ||| (rd x (i + 5) <<< 40) ||| (rd x (i + 6) <<< 48) ||| (rd x (i + 7) <<< 56)

def h1 (a : UInt64) : UInt64 :=
  a % (a + a) * a

def h2 (a b : UInt64) : UInt64 :=
  match a with
    | 1 => let v1 := 4294967295 + a; let v2 := 256;
      v2 / v2
    | 255 => 31 - (h1 a)
    | _ => b

def g (a b c : UInt64) : UInt64 :=
  let v3 := (c + c) * (h2 b b); if (v3) + (h2 31 b) * (255) % v3 * (v3) < 255 then v3 ||| c |> h1 else match a with
  | 255 => v3 <<< 6
  | 5 =>
      if b == v3 then 31 else 31 ||| c
  | 7 =>
      b &&& v3
  | p4 => v3 ||| c - v3

def f2 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, s => s
  | n + 1, x, i, s => f2 n x (i + 1) (h1 s)

def w (x : List UInt8) (v : UInt64) : List UInt8 :=
  put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)

def m (x : List UInt8) : List UInt8 := g (r x 0) (r x 8) (f2 (len' x) x 0 (r x 16)) |> w x
