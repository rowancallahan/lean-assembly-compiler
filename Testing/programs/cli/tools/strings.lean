-- strings [-a] [-n N] < FILE: the pieces of at least N (4) printable characters.
-- lib: Text Args Opts Num
-- stdin: yes
-- args: count
-- status: first
-- where the printable characters from i on end
def textEnd : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => i
  | n + 1, x, i, e => if i < e && (rd x i == 9 || 32 ≤ rd x i && rd x i < 127) then textEnd n x (i + 1) e else i
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, k, i, e, o => o
  | n + 1, x, k, i, e, o =>
    if i < e then
      let j : UInt64 := textEnd (len' x) x i e
      go n x k (nextLine j e) e (if j - i < k then o else put (copy (len' x) x i j o) 10)
    else o
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p := optOf x 0x61 0x6e 110
  let k : UInt64 := if p.val == 0 then 4 else num x p.val
  if p.ops != e || k == 0 || 1099511627776 < k then put [] 1 else go (len' x) x k e (len x) (put [] 0)
