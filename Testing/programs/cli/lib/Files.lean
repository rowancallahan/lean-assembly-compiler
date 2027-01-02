-- a file in the block is its length in 4 bytes, high one first, and its bytes
def size (x : List UInt8) (i : UInt64) : UInt64 := ((rd x i * 256 + rd x (i + 1)) * 256 + rd x (i + 2)) * 256 + rd x (i + 3)
