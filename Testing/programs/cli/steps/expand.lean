-- expand as a step. The state: the column, in 8 bytes. (Here because its output can be 4096 times as long as the piece: then the step stops and gets half of it.)
structure Out where
  o : List UInt8
  c : UInt64
def goOn : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → Out
  | 0, x, t, i, e, c, o => { o := o, c := c }
  | n + 1, x, t, i, e, c, o =>
    if i < e then
      let b : UInt64 := rd x i
      if b == 9 then goOn n x t (i + 1) e (c + (t - c % t)) (fill 4096 x (t - c % t) 32 o)
      else goOn n x t (i + 1) e (if b == 10 then 0 else if b == 8 then (if c == 0 then 0 else c - 1) else c + 1) (put o b)
    else { o := o, c := c }
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p := optOf x 0 0x74 116
  let t : UInt64 := if p.val == 0 then 8 else num x p.val
  if p.ops != e || t == 0 || 4096 < t then close x 0 1 [] else
  let i : UInt64 := pieceAt x e
  let r := goOn (len' x) x t i (len x) (if i == e + 5 then 0 else word 8 x (e + 5)) []
  let c : UInt64 := r.c
  close x 8 0 (putWord 8 x c r.o)
