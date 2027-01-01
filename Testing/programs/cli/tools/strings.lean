-- strings [-a] [-n N] [-t d|o|x] < FILE: the pieces of at least N (4) printable characters; with -t the place of each in
-- front of it, in decimal, octal or hexadecimal.
-- lib: Text Args Opts Num
-- stdin: yes
-- args: count
-- status: first
-- where the printable characters from i on end
def textEnd : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => i
  | n + 1, x, i, e => if i < e && (rd x i == 9 || 32 ≤ rd x i && rd x i < 127) then textEnd n x (i + 1) e else i
-- append v in the base b (2 to 16)
def digitsIn : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, b, o => o
  | n + 1, x, v, b, o =>
    let d : UInt64 := if v < b then v else v % b
    let c : UInt64 := if d < 10 then 48 + d else 87 + d
    if v < b then put o c else put (digitsIn n x (v / b) b o) c
-- b is the base for the places, 0 for none; s is where the file starts
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, k, b, s, i, e, o => o
  | n + 1, x, k, b, s, i, e, o =>
    if i < e then
      let j : UInt64 := textEnd (len' x) x i e
      go n x k b s (nextLine j e) e (if j - i < k then o else put (copy (len' x) x i j (if b == 0 then o else put (digitsIn 64 x (i - s) b o) 32)) 10)
    else o
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p := optOf x 0x61 0x6e74 110
  let t := optOf x 0x61 0x6e74 116
  let k : UInt64 := if p.val == 0 then 4 else num x p.val
  if p.ops != e || k == 0 || 1099511627776 < k then put [] 1 else
  let c : UInt64 := if t.val == 0 then 0 else if rd x t.val != 0 && rd x (t.val + 1) == 0 then rd x t.val else 1
  if c != 0 && c != 100 && c != 111 && c != 120 then put [] 1 else
  let b : UInt64 := if c == 100 then 10 else if c == 111 then 8 else if c == 120 then 16 else 0
  go (len' x) x k b e e (len x) (put [] 0)
