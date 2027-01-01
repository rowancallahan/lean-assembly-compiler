-- expand as a step. The state: the column, in 8 bytes. (Here because its output can be 65536 times as long as the piece: then the step stops and gets half of it.)
structure Out where
  o : List UInt8
  c : UInt64
-- t, v and stopAfter as in the whole tool
def goOn : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → Out
  | 0, x, t, v, i, e, c, o => { o := o, c := c }
  | n + 1, x, t, v, i, e, c, o =>
    if i < e then
      let b : UInt64 := rd x i
      if b == 9 then
        let s : UInt64 := stopAfter x t v c
        if s == 0 then goOn n x t v (i + 1) e (c + 1) (put o 32)
        else goOn n x t v (i + 1) e s (fill 65536 x (s - c) 32 o)
      else goOn n x t v (i + 1) e (if b == 10 then 0 else if b == 8 then (if c == 0 then 0 else c - 1) else c + 1) (put o b)
    else { o := o, c := c }
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let g := optOf x 0 0x74 116
  if g.ops != e then close x 0 1 [] else
  let v : UInt64 := g.val
  let k : UInt64 := if v == 0 then 1 else stopCount (len' x) x v 0 0
  if k == 0 then close x 0 1 [] else
  let t : UInt64 := if v == 0 then 8 else if k == 1 then itemValue (len' x) x (nextItem (len' x) x v) (itemEnd (len' x) x (nextItem (len' x) x v)) 0 else 0
  let i : UInt64 := pieceAt x e
  let r := goOn (len' x) x t v i (len x) (if i == e + 5 then 0 else word 8 x (e + 5)) []
  let c : UInt64 := r.c
  close x 8 0 (putWord 8 x c r.o)
