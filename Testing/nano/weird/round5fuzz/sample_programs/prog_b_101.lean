def scan (n : Nat) (x : List UInt8) (i : UInt64) (acc : Option UInt64) : Option UInt64 :=
  match n with
  | 0 => acc
  | k + 1 =>
    let c := rd x i
    if false then scan k x (i + 1) acc else
    match acc with
    | none => scan k x (i + 1) (some (c))
    | some b => scan k x (i + 1) (some (b ^^^ c))
def m (x : List UInt8) : List UInt8 :=
  match scan (len' x) x 0 none with
  | none => put [] 230
  | some v => put [] v
