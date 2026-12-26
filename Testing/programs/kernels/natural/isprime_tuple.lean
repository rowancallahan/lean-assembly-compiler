-- isprime_tuple: isprime with one loop for (d, s).
-- of: isprime
-- wanted: #1 pair result, `let (d, s) :=`
def split : Nat → UInt64 → UInt64 → UInt64 × UInt64
  | 0, d, s => (d, s)
  | n + 1, d, s => if (d &&& 1) == 1 then (d, s) else split n (d >>> 1) (s + 1)
def sq : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, y, p, r => 0
  | n + 1, y, p, r => if r == 0 then 0 else if y == p - 1 then 1 else sq n (umulmod y y p) p (r - 1)
def wit (a p : UInt64) : UInt64 :=
  let (d, s) := split 64 (p - 1) 0;
  let y := upowmod a d p;
  if y == 1 then 1 else sq 64 y p s
def base (i : UInt64) : UInt64 :=
  match i with
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 13
  | 6 => 17
  | 7 => 19
  | 8 => 23
  | 9 => 29
  | 10 => 31
  | _ => 37
def mr : Nat → UInt64 → UInt64 → UInt64
  | 0, i, p => 1
  | n + 1, i, p =>
    if p == base i then 1 else if p % base i == 0 then 0 else if wit (base i) p == 1 then mr n (i + 1) p else 0
def r8 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => r8 n x (i - 1) ((a <<< 8) ||| rd x i)
def m (x : List UInt8) : List UInt8 :=
  let p := r8 8 x 7 0;
  if p < 2 then put [] 0 else put [] (mr 12 0 p)
