import Curve
import Cache
import Std.Data.HashMap

/-! `paintpage SHAPES OUT`: reads what `VIEW_DUMP=SHAPES view ...` wrote, paints
the shapes on white with the letter cache (`Quick.paintUses`), writes `w * h`
greys.  Prints the time the first painting takes (cutting curves, finding equal
letters, painting each once, drawing) and a second drawing with the letters
kept.  A file that ends too early stops the program. -/

open Paint Paint.Quick

def int32 (b : ByteArray) (at_ : Nat) : Int :=
  let v := (b.get! at_).toNat + 256 * (b.get! (at_ + 1)).toNat + 65536 * (b.get! (at_ + 2)).toNat
    + 16777216 * (b.get! (at_ + 3)).toNat
  if v < 2147483648 then (v : Int) else (v : Int) - 4294967296

structure Curved where
  grey : Nat
  rule : Rule
  shape : List Contour

def parse (b : ByteArray) : IO (Nat × Nat × Array Curved) := do
  let mut pos := 0
  let read := fun (p : Nat) => (int32 b p).toNat
  unless b.size ≥ 12 do throw (IO.userError "short file")
  let w := read 0
  let h := read 4
  let n := read 8
  pos := 12
  let mut out : Array Curved := Array.mkEmpty n
  for _ in [0:n] do
    unless pos + 12 ≤ b.size do throw (IO.userError "short file")
    let colour := read pos
    let rule : Rule := if read (pos + 4) == 0 then .nonzero else .evenodd
    let nc := read (pos + 8)
    pos := pos + 12
    let mut shape : List Contour := []
    for _ in [0:nc] do
      unless pos + 12 ≤ b.size do throw (IO.userError "short file")
      let start : Q := ⟨int32 b pos, int32 b (pos + 4)⟩
      let np := read (pos + 8)
      pos := pos + 12
      let mut pieces : List Piece := []
      for _ in [0:np] do
        unless pos + 12 ≤ b.size do throw (IO.userError "short file")
        let kind := read pos
        unless 1 ≤ kind && kind ≤ 3 && pos + 4 + 8 * kind ≤ b.size do throw (IO.userError "bad piece")
        let q := fun (k : Nat) => (⟨int32 b (pos + 4 + 8 * k), int32 b (pos + 8 + 8 * k)⟩ : Q)
        let piece : Piece := if kind == 1 then .line (q 0)
          else if kind == 2 then .quad (q 0) (q 1) else .cubic (q 0) (q 1) (q 2)
        pieces := piece :: pieces
        pos := pos + 4 + 8 * kind
      shape := ⟨start, pieces.reverse⟩ :: shape
    out := out.push ⟨colour, rule, shape.reverse⟩
  return (w, h, out)

/-- Equal letters once.  A shape is moved by whole pixels so that its first
corner is inside pixel (0, 0); shapes that are then equal are one letter.
(Outside the proofs; `assert` checks each use against the shape it stands for.) -/
def letters (shapes : Array Curved) : IO (Array (Rule × QShape) × List Use) := do
  let mut seen : Std.HashMap (Bool × List (List (Int × Int))) Nat := {}
  let mut out : Array (Rule × QShape) := #[]
  let mut uses : Array Use := Array.mkEmpty shapes.size
  for s in shapes do
    let flat := flatten s.shape
    let (dx, dy) := match flat with
      | (q :: _) :: _ => (q.x / 256, q.y / 256)
      | _ => (0, 0)
    let moved := shift (-dx) (-dy) flat
    let odd := match s.rule with | .evenodd => true | .nonzero => false
    let key := (odd, moved.map fun c => c.map fun q => (q.x, q.y))
    let n ← match seen[key]? with
      | some n => pure n
      | none =>
        seen := seen.insert key out.size
        out := out.push (s.rule, moved)
        pure (out.size - 1)
    let back := shift dx dy (out.getD n (.nonzero, [])).2
    unless back.map (fun c => c.map fun q => (q.x, q.y))
        == flat.map (fun c => c.map fun q => (q.x, q.y)) do
      throw (IO.userError "a letter was taken for another")
    uses := uses.push ⟨n, dx, dy, s.grey⟩
  return (out, uses.toList)

def main (args : List String) : IO Unit := do
  let [src, dst] := args | throw (IO.userError "usage: paintpage SHAPES OUT")
  let (w, h, shapes) ← parse (← IO.FS.readBinFile src)
  let t0 ← IO.monoMsNow
  let (kinds, uses) ← letters shapes
  let stamps := stampsOf kinds
  let pic := drawUses stamps w h uses (ByteArray.mk (Array.replicate (w * h) 255))
  unless pic.size == w * h do throw (IO.userError "wrong size")
  let t1 ← IO.monoMsNow
  -- ten more drawings, each over the last one, so that none can be skipped
  let mut again := pic
  for _ in [0:10] do
    again := drawUses stamps w h uses again
  unless again.size == w * h do throw (IO.userError "wrong size")
  let t2 ← IO.monoMsNow
  IO.println s!"{w} x {h}, {shapes.size} shapes, {kinds.size} letters, painted in {t1 - t0} ms, drawn again ten times in {t2 - t1} ms"
  IO.FS.writeBinFile dst pic
