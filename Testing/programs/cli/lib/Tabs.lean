-- the tab stops of `-t`: one number n (a stop at every multiple of n) or a list of ascending numbers, with commas or
-- blanks between them. The text is read in the input block, from where the option's value starts, up to its 0 byte.
def between (b : UInt64) : UInt64 := if b == 44 || b == 32 || b == 9 then 1 else 0
-- past the commas and blanks from i on
def nextItem : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if between (rd x i) == 1 then nextItem n x (i + 1) else i
def itemEnd : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if 48 ≤ rd x i && rd x i ≤ 57 then itemEnd n x (i + 1) else i
-- the number in i .. j - 1; 65537 stands for every larger one than 65536
def itemValue : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, j, v => v
  | n + 1, x, i, j, v =>
    if i < j then itemValue n x (i + 1) j (if 65536 < v * 10 + (rd x i - 48) then 65537 else v * 10 + (rd x i - 48)) else v
-- how many stops the text from i on has, 0 if it is no list; p is the stop before, k how many were read
def stopCount : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, p, k => 0
  | n + 1, x, i, p, k =>
    let a : UInt64 := nextItem (len' x) x i
    if rd x a == 0 then k else
    let j : UInt64 := itemEnd (len' x) x a
    if j == a then 0 else
    let v : UInt64 := itemValue (len' x) x a j 0
    if v ≤ p || 65536 < v then 0 else stopCount n x j v (k + 1)
-- the first stop from i on that is behind column c, 0 if there is none
def laterStop : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, c => 0
  | n + 1, x, i, c =>
    let a : UInt64 := nextItem (len' x) x i
    if rd x a == 0 then 0 else
    let j : UInt64 := itemEnd (len' x) x a
    let v : UInt64 := itemValue (len' x) x a j 0
    if c < v then v else laterStop n x j c
-- the next stop behind column c, 0 if there is none: t is the single number, or 0 and the list is at p
def stopAfter (x : List UInt8) (t p c : UInt64) : UInt64 := if t == 0 then laterStop (len' x) x p c else c + (t - c % t)
