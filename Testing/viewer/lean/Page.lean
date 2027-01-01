import Quick

/-! `paintpage SHAPES OUT`: reads what `VIEW_DUMP=SHAPES view ...` wrote, paints
the shapes with `Quick.paint` on white, writes `w * h` greys.  Prints the time
of the painting alone.  A file that ends too early stops the program. -/

open Paint Paint.Quick

def int32 (b : ByteArray) (at_ : Nat) : Int :=
  let v := (b.get! at_).toNat + 256 * (b.get! (at_ + 1)).toNat + 65536 * (b.get! (at_ + 2)).toNat
    + 16777216 * (b.get! (at_ + 3)).toNat
  if v < 2147483648 then (v : Int) else (v : Int) - 4294967296

def parse (b : ByteArray) : IO (Nat × Nat × Array Placed) := do
  let mut pos := 0
  let read := fun (p : Nat) => (int32 b p).toNat
  unless b.size ≥ 12 do throw (IO.userError "short file")
  let w := read 0
  let h := read 4
  let n := read 8
  pos := 12
  let mut out : Array Placed := Array.mkEmpty n
  for _ in [0:n] do
    unless pos + 12 ≤ b.size do throw (IO.userError "short file")
    let colour := read pos
    let rule : Rule := if read (pos + 4) == 0 then .nonzero else .evenodd
    let nc := read (pos + 8)
    pos := pos + 12
    let mut shape : QShape := []
    for _ in [0:nc] do
      let np := read pos
      pos := pos + 4
      unless pos + 8 * np ≤ b.size do throw (IO.userError "short file")
      let mut contour : List Q := []
      for k in [0:np] do
        let at_ := pos + 8 * (np - 1 - k)
        contour := ⟨int32 b at_, int32 b (at_ + 4)⟩ :: contour
      pos := pos + 8 * np
      shape := contour :: shape
    out := out.push ⟨colour, rule, shape.reverse⟩
  return (w, h, out)

def main (args : List String) : IO Unit := do
  let [src, dst] := args | throw (IO.userError "usage: paintpage SHAPES OUT")
  let (w, h, shapes) ← parse (← IO.FS.readBinFile src)
  let t0 ← IO.monoMsNow
  let pic := paintAll w h shapes.toList
  unless pic.size == w * h do throw (IO.userError "wrong size")
  let t1 ← IO.monoMsNow
  IO.println s!"{w} x {h}, {shapes.size} shapes, painted in {t1 - t0} ms"
  IO.FS.writeBinFile dst pic
