def r (x : List UInt8) (i : UInt64) : UInt64 :=
  rd x i ||| (rd x (i + 1) <<< 8) ||| (rd x (i + 2) <<< 16) ||| (rd x (i + 3) <<< 24) ||| (rd x (i + 4) <<< 32) ||| (rd x (i + 5) <<< 40) ||| (rd x (i + 6) <<< 48) ||| (rd x (i + 7) <<< 56)

def h1 (a : UInt64) : UInt64 :=
  if (255) < a * a * 32 then a else a

def g (a b c : UInt64) : UInt64 :=
  if b <<< 27 < a ||| (b) * (65) then
    match c with
      | 3 => let v2 : UInt64 := a;
        (v2)
      | p1 => let v3 := 7;
        b + 0 - a / p1
  else
    h1 a

def w (x : List UInt8) (v : UInt64) : List UInt8 :=
  put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)

def m (x : List UInt8) : List UInt8 := w x $ g (r x 0) (r x 8) (r x 16)
