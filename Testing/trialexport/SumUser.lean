import Nano.Main.Prelude
/- TRIAL: a three-field nested structure, `match` on a structure, an enum, `Option`, `do` in `Option` and in `Id`. -/
inductive Color where | red | green | blue

structure Pix where
  c : Color
  w : UInt64
  h : UInt64

def next (c : Color) : Color := match c with | .red => .green | .green => .blue | .blue => .red

def turn (p : Pix) : Pix := match p with | ⟨c, w, h⟩ => ⟨next c, h, w⟩

def code (p : Pix) : UInt64 := match p.c with | .red => p.w | _ => p.h + 9

def half (a : UInt64) : Option UInt64 := if a < 10 then none else some (a / 2)

def two (a : UInt64) : Option UInt64 := do
  let b ← half a
  let c ← half b
  return b + c

def clip (a : UInt64) : UInt64 := Id.run do
  let mut b := a + 1
  if b < 5 then b := b * 2
  return b

def m (s : List UInt8) : List UInt8 :=
  let p := turn (turn (Pix.mk .red (rd s 0) (rd s 1)))
  let r := match two (rd s 0) with | none => 1 | some a => a
  put (put (put [] (code p)) r) (clip (rd s 1))
