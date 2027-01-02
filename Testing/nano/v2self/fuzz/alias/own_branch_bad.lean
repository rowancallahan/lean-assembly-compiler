-- both branches take a buffer that is used after the `if`: refused by the ownership stage o41 only (stage/stages.txt); own_branch_ok is the same without the second use
def f (a : UInt64) (b : Buf) : UInt64 := let c := (if a == 0 then bpush b 1 else bpush b 2); bsize c + bsize b
def m (x : List UInt8) : List UInt8 := put [] (f (rd x 0) (bpush bnew 7))
