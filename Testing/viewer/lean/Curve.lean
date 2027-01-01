import Quick

/-! Curves.  A curved shape **means** the polygon that this rule makes of it;
the rule is part of the definition.  Whole numbers only.

A curve is cut at `t = k/n`, `k = 1 .. n`, into `n` straight lines; each cut
point is the curve's exact point rounded to the nearest 1/256 of a pixel,
halves up.  `n` is the first of 1, 2, 4, ... 64 that is large enough for the
curve's bend `d` (the largest second difference of its control points, in x or
in y): `d <= 40 n²` for a quadratic and `3 d <= 40 n²` for a cubic. -/

namespace Paint.Quick

inductive Piece where
  | line (p : Q)
  | quad (c p : Q)
  | cubic (c1 c2 p : Q)

structure Contour where
  start : Q
  pieces : List Piece

/-- `num / den` to the nearest whole number, halves up; `den > 0`. -/
def nearest (num den : Int) : Int := (2 * num + den) / (2 * den)

/-- The second difference at the middle point, the larger of x and y. -/
def bend (a b c : Q) : Nat := max (a.x - 2 * b.x + c.x).natAbs (a.y - 2 * b.y + c.y).natAbs

/-- The first `n = 1, 2, 4, ... 64` with `d <= 40 n²`. -/
def piecesFor (d : Nat) : Nat → Nat → Nat
  | n, 0 => n
  | n, k + 1 => if d ≤ 40 * n * n then n else piecesFor d (2 * n) k

def quadPoint (a b c : Q) (n k : Nat) : Q :=
  let t : Int := k
  let u : Int := (n : Int) - t
  let f := fun (p q r : Int) => nearest (u * u * p + 2 * u * t * q + t * t * r) ((n : Int) * n)
  ⟨f a.x b.x c.x, f a.y b.y c.y⟩

def cubicPoint (a b c d : Q) (n k : Nat) : Q :=
  let t : Int := k
  let u : Int := (n : Int) - t
  let f := fun (p q r s : Int) =>
    nearest (u * u * u * p + 3 * u * u * t * q + 3 * u * t * t * r + t * t * t * s) ((n : Int) * n * n)
  ⟨f a.x b.x c.x d.x, f a.y b.y c.y d.y⟩

/-- The corners a piece adds after its start `a`, and where it ends. -/
def corners (a : Q) : Piece → List Q × Q
  | .line p => ([p], p)
  | .quad c p =>
    let n := piecesFor (bend a c p) 1 6
    ((List.range n).map fun k => quadPoint a c p n (k + 1), p)
  | .cubic c1 c2 p =>
    let n := piecesFor (3 * max (bend a c1 c2) (bend c1 c2 p)) 1 6
    ((List.range n).map fun k => cubicPoint a c1 c2 p n (k + 1), p)

def cut (a : Q) : List Piece → List Q
  | [] => []
  | p :: rest => (corners a p).1 ++ cut (corners a p).2 rest

def flatten (s : List Contour) : QShape := s.map fun c => c.start :: cut c.start c.pieces

end Paint.Quick
