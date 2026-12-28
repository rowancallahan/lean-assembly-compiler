-- sort [-ru] < FILE: the lines in the order of their bytes; -r: the other way round, -u: equal lines once.
-- lib: Text Args Opts Order Same Sort
-- stdin: yes
-- args: count
-- status: first
-- print the lines k .. of the buffer; with u = 1 not those equal to the one before (p; 0: none)
def print : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → List UInt8 → List UInt8
  | 0, x, u, e, p, k, b, o => o
  | n + 1, x, u, e, p, k, b, o =>
    if k < bsize b then
      let i : UInt64 := bget b k
      let j : UInt64 := lineEnd (len' x) x i e
      if u == 1 && p != 0 && same (len' x) x p (lineEnd (len' x) x p e) i j == 1 then print n x u e i (k + 1) b o
      else print n x u e i (k + 1) b (put (copy (len' x) x i j o) 10)
    else o
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  if (optOf x 0x7275 0 0).ops != e then put [] 2 else
  let r : UInt64 := if (optOf x 0x7275 0 114).val == 0 then 0 else 1
  let u : UInt64 := if (optOf x 0x7275 0 117).val == 0 then 0 else 1
  let a := starts (len' x) x e (len x) bnew
  let k : UInt64 := bsize a
  let b := sorted 64 x r (len x) 0 k a
  print (len' x) x u (len x) 0 (bsize b - k) b (put [] 0)
