-- asa < FILE: the first character of a line is a command for a printer: `0` an empty line first, `1` a new page first, `+` over the line before; any other: nothing.
-- lib: Text Args
-- stdin: yes
-- args: count
-- status: first
-- f: 1 for the first line
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, f, i, e, o => o
  | n + 1, x, f, i, e, o =>
    if i < e then
      let j : UInt64 := lineEnd (len' x) x i e
      let c : UInt64 := if i < j then rd x i else 32
      let o1 := if f == 1 then o else if c == 43 then put o 13 else put o 10
      let o2 := if c == 48 then put o1 10 else if c == 49 then put o1 12 else o1
      go n x 0 (nextLine j e) e (copy (len' x) x (i + 1) j o2)
    else if f == 1 then o else put o 10
def m (x : List UInt8) : List UInt8 :=
  if rd x 0 != 0 then put [] 1 else go (len' x) x 1 1 (len x) (put [] 0)
