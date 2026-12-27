/- TRIAL: `UInt32` arithmetic (a hash step, FNV-1a, then shifts, division and tests). -/
structure St where
  h : UInt32
  n : UInt32

def step (s : St) (b : UInt32) : St := { s with h := (s.h ^^^ b) * 16777619, n := s.n + 1 }

def go : Nat → List UInt8 → UInt64 → St → St
  | 0, _, _, s => s
  | k + 1, x, i, s => go k x (i + 1) (step s (rd x i).toUInt32)

def fin (s : St) : UInt32 :=
  let a := (s.h <<< 5) - (s.h >>> s.n)
  if a < s.h && a != 7 then a / (s.n + 1) else a % 1000 - s.n

def m (x : List UInt8) : List UInt8 :=
  let r := fin (go (len' x) x 0 ⟨2166136261, 0⟩)
  put (put (put (put [] r.toUInt64) (r >>> 8).toUInt64) (r >>> 16).toUInt64) (r >>> 24).toUInt64
