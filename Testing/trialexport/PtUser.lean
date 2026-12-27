import Nano.Main.Prelude
/- TRIAL: the user's program, plain Lean (a structure: built, passed, projected, updated; one fuel loop over it). -/
structure Pt where
  x : UInt64
  y : UInt64

def bump (p : Pt) (k : UInt64) : Pt := { p with x := p.y + k }

def walk : Nat → List UInt8 → UInt64 → Pt → Pt
  | 0, _, _, p => p
  | n + 1, s, i, p => walk n s (i + 1) (bump p (rd s i))

def m (s : List UInt8) : List UInt8 :=
  let p := walk (len' s) s 0 (Pt.mk 1 2)
  let q := { p with y := p.x * 3 }
  put (put [] q.x) q.y
