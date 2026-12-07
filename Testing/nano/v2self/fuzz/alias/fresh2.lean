-- fresh2: two `bnew` arguments in one call, once per loop step (the x86 pass-1 pattern `e121 c n bnew bnew i`).
-- Two separate buffers; each BNEW reserves 8(κ+2) bytes of bump heap (κ = 2^21) that is never reclaimed, so a run
-- needs about 32 MiB per step: B2's code ends with status -1 (out of work memory) once 2n(16 MiB + 16) > work.
-- expect: n input bytes -> one byte 2n mod 256 (Lean #eval), when the work memory suffices.
def f (z o : Buf) : Buf := bpush (bpush o 5) (bget z 0)
def h : Nat → UInt64 → UInt64
  | 0, a => a
  | k + 1, a => h k (a + bsize (f bnew bnew))
def m (x : List UInt8) : List UInt8 := put [] (h (len' x) 0)
