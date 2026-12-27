-- a loop step passes one buffer twice: refused by the ownership stage o41 only (stage/stages.txt); own_loop_ok is the same without the second use
def h : Nat → Buf → Buf → Buf
  | 0, b, c => bpush b (bsize c)
  | n + 1, b, c => h n b b
def m (x : List UInt8) : List UInt8 := put [] (bsize (h 3 (bpush bnew 7) bnew))
