import Area

/-! `lean --run Test.lean`: random polygons on 8 x 8 pixels.  Writes, per
shape, its points and four 8 x 8 grey pictures: exact area, the definition at
16 x 16 and at 64 x 64 samples, and the faster way at 16 x 16.  Stops if the
faster way differs from the definition. -/

open Paint

def next (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

/-- `k` corners on a grid of 1/64 pixel. -/
def corners : Nat → Nat → List Pt × Nat
  | 0, s => ([], s)
  | k + 1, s =>
    let s1 := next s
    let s2 := next s1
    let p : Pt := ⟨(((s1 / 65536) % 513 : Nat) : Rat) / 64, (((s2 / 65536) % 513 : Nat) : Rat) / 64⟩
    let (rest, s3) := corners k s2
    (p :: rest, s3)

def grid (f : Int → Int → Nat) : List Nat :=
  (List.range 8).flatMap fun (j : Nat) => (List.range 8).map fun (i : Nat) => f (i : Int) (j : Int)

def main : IO Unit := do
  let mut seed := 7
  for n in List.range 300 do
    let k := if n % 3 == 2 then 5 else 3           -- triangles, some pentagons
    let (c, seed') := corners k seed
    seed := seed'
    let shape : Shape := [c]
    let fast := grid (pictureFast .nonzero shape 16 16)
    let def16 := grid (picture .nonzero shape 16 16)
    unless fast == def16 do throw (IO.userError s!"fast differs from the definition at shape {n}")
    let exact := grid (exactGrey .nonzero shape)
    let def64 := grid (pictureFast .nonzero shape 64 64)
    let pts := c.map fun p => s!"{(p.x * 64).floor} {(p.y * 64).floor}"
    IO.println s!"{k} {" ".intercalate pts}"
    for g in [exact, def16, def64, fast] do
      IO.println (" ".intercalate (g.map toString))
