/- `Int`: every operation, signs, a structure with an `Int` field, a loop -/
structure Acc where
  s : Int
  n : Nat
def val (b : UInt64) : Int := (b.toNat : Int) - 128
def go (x : List UInt8) (i : UInt64) (k : Nat) (a : Acc) : Acc := match k with
  | 0 => a
  | k + 1 => go x (i + 1) k { a with s := a.s * 3 + val (rd x i), n := a.n + 1 }
def bytes2 (z : Int) : UInt64 := (z % 65536).toNat.toUInt64
def m (x : List UInt8) : List UInt8 :=
  let a := go x 0 x.length ⟨-5, 0⟩
  let q := a.s / val (rd x 0)
  let r := a.s % val (rd x 1)
  let g : UInt64 := if a.s ≤ q ∧ r ≠ 0 then 1 else if a.s = -5 then 2 else 0
  let u := bytes2 a.s; let v := bytes2 q; let w := bytes2 r
  put (put (put (put (put (put (put [] g) u) (u / 256)) v) (v / 256)) w) (a.s.natAbs % 251).toUInt64
