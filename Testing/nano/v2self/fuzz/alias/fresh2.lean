-- fresh2: two `bnew` arguments in one call, once per loop step (the x86 pass-1 pattern `e121 c n bnew bnew i`).
-- From keep_round1_aliasfix (Testing/notes/ALIAS_BUG.md). Before SCALAR_FREE each step kept 2 x 16 MiB of heap
-- (status −12 from n = 16 at 512 MiB); now `bsize (f bnew bnew)` releases both buffers (Testing/notes/SCALAR_FREE.md).
-- expect: n input bytes -> one byte 2n mod 256 (Lean #eval).
def f (z o : Buf) : Buf := bpush (bpush o 5) (bget z 0)
def h : Nat → UInt64 → UInt64
  | 0, a => a
  | k + 1, a => h k (a + bsize (f bnew bnew))
def m (x : List UInt8) : List UInt8 := put [] (h (len' x) 0)
