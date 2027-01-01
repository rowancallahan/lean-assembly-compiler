import Quick

/-! The letter cache.  A letter is painted once, into its own small picture of
coverages (a stamp); drawing it somewhere only blends the stamp there. -/

namespace Paint.Quick

/-- The shape moved by whole pixels. -/
def shift (dx dy : Int) (s : QShape) : QShape :=
  s.map fun c => c.map fun q => ⟨q.x + 256 * dx, q.y + 256 * dy⟩

/-- A painted letter: its box in pixels and the coverage of each pixel of it. -/
structure Stamp where
  x0 : Int
  y0 : Int
  bw : Nat
  bh : Nat
  cov : ByteArray

def emptyStamp : Stamp := ⟨0, 0, 0, 0, ByteArray.empty⟩

def stamp (r : Rule) (s : QShape) : Stamp :=
  match s.flatMap id with
  | [] => emptyStamp
  | q :: _ =>
    let x0 := minOf Q.x s q.x / 256
    let y0 := minOf Q.y s q.y / 256
    let bw := (ceilDiv (maxOf Q.x s q.x) 256 - x0).toNat
    let bh := (ceilDiv (maxOf Q.y s q.y) 256 - y0).toNat
    let es := qedges s
    ⟨x0, y0, bw, bh, ByteArray.mk ((List.range bh).flatMap fun (j : Nat) =>
      let row := pixelRow r (active es (y0 + j)) x0 bw (y0 + j)
      (List.range bw).map fun i => (grey (row.getD i 0) 256).toUInt8).toArray⟩

/-- Blends `cov[c], cov[c+1], ...` (`k` of them) into `pic` at `b, b+1, ...`. -/
def blitRow (colour : Nat) (cov : ByteArray) : Nat → Nat → Nat → ByteArray → ByteArray
  | 0, _, _, pic => pic
  | k + 1, c, b, pic =>
    let a := (cov.get! c).toNat
    blitRow colour cov k (c + 1) (b + 1)
      (if a == 0 then pic else pic.set! b (blend (pic.get! b).toNat colour a).toUInt8)

/-- The picture rows `j, j+1, ...` (`k` of them), `n` columns from `xa`.  The
stamp's top left pixel is at `(left, top)`. -/
def blitRows (colour w : Nat) (st : Stamp) (left top : Int) (xa n : Nat) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, pic => pic
  | k + 1, j, pic =>
    blitRows colour w st left top xa n k (j + 1)
      (blitRow colour st.cov n (((j : Int) - top).toNat * st.bw + ((xa : Int) - left).toNat)
        (j * w + xa) pic)

/-- Draws the stamp moved by `(dx, dy)` pixels in grey `colour` on a `w * h`
picture; what falls outside the picture is cut off. -/
def draw (st : Stamp) (dx dy : Int) (colour w h : Nat) (pic : ByteArray) : ByteArray :=
  let left := st.x0 + dx
  let top := st.y0 + dy
  let xa := hold left w
  let xb := hold (left + st.bw) w
  let ya := hold top h
  let yb := hold (top + st.bh) h
  blitRows colour w st left top xa (xb - xa) (yb - ya) ya pic

/-- One use of a letter: which, where (in whole pixels), which grey. -/
structure Use where
  letter : Nat
  dx : Int
  dy : Int
  grey : Nat

def stampsOf (letters : Array (Rule × QShape)) : Array Stamp := letters.map fun l => stamp l.1 l.2

def drawUses (stamps : Array Stamp) (w h : Nat) (uses : List Use) (pic : ByteArray) : ByteArray :=
  uses.foldl (fun pic u => draw (stamps.getD u.letter emptyStamp) u.dx u.dy u.grey w h pic) pic

/-- A white `w * h` page with the letters drawn on it in order; each letter is
painted once, however often it is used. -/
def paintUses (w h : Nat) (letters : Array (Rule × QShape)) (uses : List Use) : ByteArray :=
  drawUses (stampsOf letters) w h uses (ByteArray.mk (Array.replicate (w * h) 255))

end Paint.Quick
