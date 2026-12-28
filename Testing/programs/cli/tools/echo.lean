-- echo WORD ..: the words with a space between them, and a newline. (No options: `-n` is a word like any other.)
-- stdin: no
def spc (c : UInt64) : UInt64 := if c == 0 then 32 else c
def go : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => if i + 1 < len x then go n x (i + 1) (put o (spc (rd x i))) else o
def m (x : List UInt8) : List UInt8 := put (go (len' x) x 0 []) 10
