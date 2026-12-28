structure P where
  x : UInt64
  y : UInt64
def grow : Nat → P → UInt64 → Buf → Buf
  | 0, p, e, b => b
  | n + 1, p, e, b => if e == p.x then b else grow n { p with x := p.x + 1, y := p.y + p.x } e (bpush b p.y)
def m (x : List UInt8) : List UInt8 :=
  let e := rd x 0 ||| (rd x 1 <<< 8) ||| (rd x 2 <<< 16);
  let c := bsize (grow 4194304 ⟨0, 0⟩ e bnew);
  put (put (put [] c) (c >>> 8)) (c >>> 16)
