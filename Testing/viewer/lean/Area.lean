import Paint

/-! The exact share of a pixel that a shape covers, as a rational number.
Used as the reference in tests; nothing is proved about it. -/

namespace Paint

/-- The height at which two edges cross, if they do. -/
def meet (e f : Pt × Pt) : Option Rat :=
  let (a, b) := e
  let (c, d) := f
  let den := (b.x - a.x) * (d.y - c.y) - (b.y - a.y) * (d.x - c.x)
  if den = 0 then none else
  let t := ((c.x - a.x) * (d.y - c.y) - (c.y - a.y) * (d.x - c.x)) / den
  let u := ((c.x - a.x) * (b.y - a.y) - (c.y - a.y) * (b.x - a.x)) / den
  if 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1 then some (a.y + t * (b.y - a.y)) else none

/-- The height at which an edge meets the upright line at `x`, if it does. -/
def atX (x : Rat) (e : Pt × Pt) : Option Rat :=
  let (a, b) := e
  if a.x = b.x then none else
  let t := (x - a.x) / (b.x - a.x)
  if 0 ≤ t ∧ t ≤ 1 then some (a.y + t * (b.y - a.y)) else none

/-- Length of the pixel row piece `[lo, hi]` that is inside, from sorted crossings. -/
def lengthIn (r : Rule) (lo hi : Rat) : List (Rat × Int) → Int → Rat
  | (x0, d) :: (x1, d1) :: rest, w =>
    let piece := if inside r (w + d) then max 0 (min x1 hi - max x0 lo) else 0
    piece + lengthIn r lo hi ((x1, d1) :: rest) (w + d)
  | _, _ => 0

/-- Cut the pixel's height wherever something changes (a corner, two edges
crossing, an edge meeting a side of the pixel).  Between two cuts the covered
width changes evenly, so the area is the height times the width in the middle. -/
def exactShare (r : Rule) (s : Shape) (i j : Int) : Rat :=
  let es := edges s
  let lo : Rat := i
  let top : Rat := j
  let ys := [top, top + 1]
    ++ es.map (fun e => e.1.y)
    ++ es.flatMap (fun e => es.filterMap (meet e))
    ++ es.filterMap (atX lo) ++ es.filterMap (atX (lo + 1))
  let cuts := (ys.filter fun y => top ≤ y ∧ y ≤ top + 1).mergeSort (fun a b => a ≤ b)
  ((cuts.zip (cuts.drop 1)).map fun (y0, y1) =>
    if y0 = y1 then 0 else
    let cs := (crossings s ((y0 + y1) / 2)).mergeSort (fun a b => a.1 ≤ b.1)
    (y1 - y0) * lengthIn r lo (lo + 1) cs 0).sum

def exactGrey (r : Rule) (s : Shape) (i j : Int) : Nat :=
  (255 * exactShare r s i j + 1 / 2).floor.toNat

end Paint
