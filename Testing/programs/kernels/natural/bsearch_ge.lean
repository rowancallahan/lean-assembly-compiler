-- bsearch_ge: bsearch with `>=` and `&&`.
-- of: bsearch
-- wanted: #3 `>=`, `&&`
def bs : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, k, l, h => l
  | n + 1, x, k, l, h =>
    if l >= h then l else
    let c := (l + h) / 2;
    if rd x (c + 1) < k then bs n x k (c + 1) h else bs n x k l c
def m (x : List UInt8) : List UInt8 :=
  if len x == 0 then [] else
  let r := bs (len' x) x (rd x 0) 0 (len x - 1);
  if r < len x - 1 && rd x (r + 1) == rd x 0 then put [] r else put [] 255
