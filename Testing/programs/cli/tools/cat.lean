-- cat [FILE ..]: the files one after the other; `-` or no file is stdin.
-- lib: Text Files
-- stdin: no
-- args: count
-- files: all
-- status: first
def go : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => if i < len x then go n x (i + 4 + size x i) (copy (len' x) x (i + 4) (i + 4 + size x i) o) else o
def m (x : List UInt8) : List UInt8 := go (len' x) x 1 (put [] 0)
