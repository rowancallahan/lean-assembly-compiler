-- pathchk -p [-P] NAME ..: status 0 if every NAME is a path that works on every POSIX system: letters, digits, `.`, `_`, `-`; up to 14 characters between slashes, up to 255 in all.
-- With -P: also no name that starts with `-`. Without -p it would have to look at the disk: status 1.
-- lib: Text Args Opts
-- stdin: no
-- args: count
-- status: first
-- 1 if the path from i on is wrong; k: characters since the last slash, t: all so far, q: -P
def wrongFrom : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, q, i, k, t => 1
  | n + 1, x, q, i, k, t =>
    let c : UInt64 := rd x i
    if c == 0 then 0 else if 255 ≤ t then 1 else
    if c == 47 then wrongFrom n x q (i + 1) 0 (t + 1) else
    if 14 ≤ k || q == 1 && k == 0 && c == 45 then 1 else
    if 65 ≤ c && c ≤ 90 || 97 ≤ c && c ≤ 122 || 45 ≤ c && c ≤ 57 || c == 95 then wrongFrom n x q (i + 1) (k + 1) (t + 1) else 1
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, q, i, e => 0
  | n + 1, x, q, i, e =>
    if i < e then (if rd x i == 0 || wrongFrom (len' x) x q i 0 0 == 1 then 1 else go n x q (argEnd (len' x) x i + 1) e) else 0
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p : UInt64 := (optOf x 0x5070 0 0).ops
  if p == 0 || p == e || (optOf x 0x5070 0 112).val == 0 then put [] 1 else
  put [] (go (len' x) x (if (optOf x 0x5070 0 80).val == 0 then 0 else 1) p e)
