structure Best where
  idx : UInt64
  f0 : UInt64
def step (n : Nat) (x : List UInt8) (i : UInt64) (acc : Option Best) : Option Best :=
  match n with
  | 0 => acc
  | k + 1 =>
    let c := rd x i
    match acc with
    | none => step k x (i + 1) (some ⟨i, rd x (i + 1)⟩)
    | some b => step k x (i + 1) (some ⟨i, rd x (i + 1)⟩)
def m (x : List UInt8) : List UInt8 :=
  match step (len' x) x 0 none with
  | none => put [] 255
  | some b => put (put ([]) b.idx) b.f0
