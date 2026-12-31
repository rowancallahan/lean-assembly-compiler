def f (a b c d e g h i : UInt64) : UInt64 :=
  let p := a * b + c / (d ||| 1);
  let q := e / (g ||| 1);
  let r := (i >>> 1) &&& (a ||| g);
  (p ^^^ q) + (r - (h <<< 3))
def go : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, s, o => o
  | n + 1, x, i, s, o => if i == 0 then o else
    let t := f s i (s + 1) (s ^^^ i) (s * 3) (i + 7) (s - i) (s <<< 7);
    go n x (i - 1) t (put o t)
def m (x : List UInt8) : List UInt8 := go 1024 x (rd x 0) 5 []
