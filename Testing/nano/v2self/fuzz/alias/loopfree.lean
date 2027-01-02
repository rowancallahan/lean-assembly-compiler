-- loopfree (SCALAR_FREE loop variant, BGET form): each step builds a fresh buffer in a call and reads one word of it;
-- the BGET releases the buffer, so the run needs the same memory for every n (Testing/notes/SCALAR_FREE.md).
-- expect: n input bytes -> one byte n mod 256 (Lean #eval).
def g (a : UInt64) : Buf := bpush (bpush bnew a) (a + 3)
def h : Nat → UInt64 → UInt64
  | 0, a => a
  | k + 1, a => h k (bget (g a) 1 - 2)
def m (x : List UInt8) : List UInt8 := put [] (h (len' x) 0)
