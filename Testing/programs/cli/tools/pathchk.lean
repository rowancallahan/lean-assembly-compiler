-- pathchk -p [-P] NAME ..: status 0 if every NAME is a path that works on every POSIX system: letters, digits, `.`, `_`, `-`; up to 14 characters between slashes, up to 255 in all.
-- With -P: also no name that starts with `-`. Without -p it would have to look at the disk: status 1. A line on stderr says why,
-- one for each NAME that fails.
-- lib: Text Args Opts Say
-- stdin: no
-- args: count
-- status: reason
-- what is wrong with the path from i on: 0 nothing, 1 too long, 2 a name too long, 3 a name starts with -, 4 a character; k: characters since the last slash, t: all so far, q: -P
def wrongFrom : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, q, i, k, t => 4
  | n + 1, x, q, i, k, t =>
    let c : UInt64 := rd x i
    if c == 0 then 0 else if 255 ≤ t then 1 else
    if c == 47 then wrongFrom n x q (i + 1) 0 (t + 1) else
    if 14 ≤ k then 2 else if q == 1 && k == 0 && c == 45 then 3 else
    if 65 ≤ c && c ≤ 90 || 97 ≤ c && c ≤ 122 || 45 ≤ c && c ≤ 57 || c == 95 then wrongFrom n x q (i + 1) (k + 1) (t + 1) else 4
-- the words for what is wrong
def why (x : List UInt8) (w : UInt64) (o : Bytes) : List UInt8 :=
  if w == 1 then say 8 x 0xa73657479622035 (say 8 x 0x3532206e61687420 (say 8 x 0x7265676e6f6c203a (o))) else if w == 2 then say 8 x 0xa7365747962 (say 8 x 0x203431206e616874 (say 8 x 0x207265676e6f6c20 (say 8 x 0x656d616e2061203a (o)))) else if w == 3 then say 8 x 0xa2d2068746977 (say 8 x 0x2073747261747320 (say 8 x 0x656d616e2061203a (o))) else if w == 4 then say 8 x 0xa656c (say 8 x 0x626174726f702074 (say 8 x 0x6f6e207369207461 (say 8 x 0x6874207265746361 (say 8 x 0x726168632061203a (o))))) else say 8 x 0xa656d616e (say 8 x 0x207974706d65203a (o))
-- the lines for the names from i on, appended to o
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, q, i, e, o => o
  | n + 1, x, q, i, e, o =>
    if i < e then
      let j : UInt64 := argEnd (len' x) x i
      let w : UInt64 := if rd x i == 0 then 5 else wrongFrom (len' x) x q i 0 0
      go n x q (j + 1) e (if w == 0 then o else why x w (copy (len' x) x i j (say 8 x 0x20 (say 8 x 0x3a6b686368746170 (o)))))
    else o
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p : UInt64 := (optOf x 0x5070 0 0).ops
  if p == 0 || p == e then put (put (say 8 x 0xa2e2e656d61 (say 8 x 0x6e205d502d5b2070 (say 8 x 0x2d206b6863687461 (say 8 x 0x70203a6567617375 ([]))))) 1) 1 else
  if (optOf x 0x5070 0 112).val == 0 then put (put (say 8 x 0xa646574726f (say 8 x 0x7070757320736920 (say 8 x 0x702d20796c6e6f20 (say 8 x 0x3a6b686368746170 ([]))))) 1) 1 else
  let o := go (len' x) x (if (optOf x 0x5070 0 80).val == 0 then 0 else 1) p e ([])
  let st : UInt64 := if len o == 0 then 0 else 1
  put (put o st) st
