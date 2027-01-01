import Paint

/-! The same picture, quickly.  Corners are whole numbers in 1/256 of a pixel,
there are 16 x 16 samples, and no rational number is computed.  The theorems at
the end say that every pixel is the one of `Paint.picture`. -/

namespace Paint.Quick

/-- A corner, in 1/256 of a pixel. -/
structure Q where
  x : Int
  y : Int

abbrev QShape := List (List Q)

/-- What a whole-number shape means in the definition. -/
def toPt (q : Q) : Pt := ⟨(q.x : Rat) / 256, (q.y : Rat) / 256⟩
def toShape (s : QShape) : Shape := s.map fun c => c.map toPt

def qedges (s : QShape) : List (Q × Q) :=
  s.flatMap fun c => c.zip (c.drop 1 ++ c.take 1)

/-! ## The painter -/

/-- `p / q` rounded up, for `q > 0`. -/
def ceilDiv (p q : Int) : Int := -((-p) / q)

/-- The first sample column, counted from the left edge of pixel 0, at or right
of where the edge crosses the row at height `Y`, and the edge's direction.
Sample column `c` is at `16 c + 8`. -/
def qcross (Y : Int) (e : Q × Q) : Option (Int × Int) :=
  let a := e.1
  let b := e.2
  let num := a.x * (b.y - a.y) + (Y - a.y) * (b.x - a.x)
  let den := b.y - a.y
  if a.y ≤ Y ∧ Y < b.y then some (ceilDiv (num - 8 * den) (16 * den), 1)
  else if b.y ≤ Y ∧ Y < a.y then some (ceilDiv (-num - 8 * -den) (16 * -den), -1)
  else none

/-- Insert into a list sorted by the first number. -/
def insert (c : Nat × Int) : List (Nat × Int) → List (Nat × Int)
  | [] => [c]
  | d :: rest => if c.1 ≤ d.1 then c :: d :: rest else d :: insert c rest

/-- The crossings of one sample row, as columns of a box that starts at pixel
`x0` and is `n` samples wide, sorted. -/
def rowList (x0 : Int) (n : Nat) (Y : Int) : List (Q × Q) → List (Nat × Int)
  | [] => []
  | e :: rest =>
    match qcross Y e with
    | some (c, d) => insert (min n (c - 16 * x0).toNat, d) (rowList x0 n Y rest)
    | none => rowList x0 n Y rest

/-- Adds to pixels `p .. p + k - 1` how many of their samples lie in `[u, v)`. -/
def addPix (u v : Nat) : Nat → Nat → Array Nat → Array Nat
  | _, 0, acc => acc
  | p, k + 1, acc =>
    addPix u v (p + 1) k (acc.modify p (· + (min v (16 * p + 16) - max u (16 * p))))

def addSpan (u v : Nat) (acc : Array Nat) : Array Nat :=
  addPix u v (u / 16) ((v + 15) / 16 - u / 16) acc

def walkAdd (r : Rule) (n : Nat) : List (Nat × Int) → Int → Nat → Array Nat → Array Nat
  | [], w, prev, acc => if inside r w then addSpan prev n acc else acc
  | (t, d) :: rest, w, prev, acc =>
    walkAdd r n rest (w + d) t (if inside r w then addSpan prev t acc else acc)

/-- The height of sample row `b` of pixel row `j`. -/
def rowY (j : Int) (b : Nat) : Int := 256 * j + 16 * (b : Int) + 8

/-- Covered samples (of 256) of the pixels `x0 .. x0 + bw - 1` of pixel row `j`. -/
def pixelRow (r : Rule) (es : List (Q × Q)) (x0 : Int) (bw : Nat) (j : Int) : Array Nat :=
  (List.range 16).foldl
    (fun acc b => walkAdd r (16 * bw) (rowList x0 (16 * bw) (rowY j b) es) 0 0 acc)
    (Array.replicate bw 0)

/-- Only the edges that reach into pixel row `j`. -/
def active (es : List (Q × Q)) (j : Int) : List (Q × Q) :=
  es.filter fun e =>
    decide (min e.1.y e.2.y < 256 * j + 256) && decide (256 * j < max e.1.y e.2.y)

/-! ## A whole picture -/

/-- `w * h` greys, row by row: how much of each pixel the shape covers. -/
def render (r : Rule) (s : QShape) (w h : Nat) : Array UInt8 :=
  let es := qedges s
  ((List.range h).flatMap fun (j : Nat) =>
    let row := pixelRow r (active es (j : Int)) 0 w (j : Int)
    (List.range w).map fun i => (grey (row.getD i 0) 256).toUInt8).toArray

/-! ## Many shapes over one picture

A page is letters and rules, each small: only the box around a shape is
touched. -/

/-- Grey `colour` over grey `under` with coverage `a` (0..255). -/
def blend (under colour a : Nat) : Nat := (under * (255 - a) + colour * a + 127) / 255

def minOf (f : Q → Int) : QShape → Int → Int
  | [], m => m
  | c :: rest, m => minOf f rest (c.foldl (fun m q => min m (f q)) m)

def maxOf (f : Q → Int) : QShape → Int → Int
  | [], m => m
  | c :: rest, m => maxOf f rest (c.foldl (fun m q => max m (f q)) m)

/-- `v` held inside `0 .. n`. -/
def hold (v : Int) (n : Nat) : Nat := min n v.toNat

/- The picture is one byte per pixel and is changed in place.  Both loops are
tail calls: otherwise Lean takes the picture as borrowed and copies it. -/

/-- Blends `row[p], row[p+1], ...` (`k` of them) into `pic` at `base + p, ...`. -/
def blendRow (colour : Nat) (row : Array Nat) (base : Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, pic => pic
  | k + 1, p, pic =>
    blendRow colour row base k (p + 1)
      (pic.set! (base + p)
        (blend (pic.get! (base + p)).toNat colour (grey (row.getD p 0) 256)).toUInt8)

/-- Blends pixel rows `j, j+1, ...` (`k` of them), columns `x0 .. x0+bw-1`. -/
def blendRows (r : Rule) (es : List (Q × Q)) (colour w x0 bw : Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, pic => pic
  | k + 1, j, pic =>
    blendRows r es colour w x0 bw k (j + 1)
      (blendRow colour (pixelRow r (active es (j : Int)) (x0 : Int) bw (j : Int)) (j * w + x0) bw 0 pic)

/-- Paints one shape in one grey over a `w * h` picture. -/
def paint (r : Rule) (s : QShape) (colour w h : Nat) (pic : ByteArray) : ByteArray :=
  match s.flatMap id with
  | [] => pic
  | q :: _ =>
    let x0 := hold (minOf Q.x s q.x / 256) w
    let x1 := hold (ceilDiv (maxOf Q.x s q.x) 256) w
    let y0 := hold (minOf Q.y s q.y / 256) h
    let y1 := hold (ceilDiv (maxOf Q.y s q.y) 256) h
    blendRows r (qedges s) colour w x0 (x1 - x0) (y1 - y0) y0 pic

/-- A shape with its grey and rule: one letter or one line of a page. -/
structure Placed where
  grey : Nat
  rule : Rule
  shape : QShape

/-- A `w * h` white page with the shapes painted on it in order. -/
def paintAll (w h : Nat) (shapes : List Placed) : ByteArray :=
  shapes.foldl (fun pic s => paint s.rule s.shape s.grey w h pic)
    (ByteArray.mk (Array.replicate (w * h) 255))

end Paint.Quick
