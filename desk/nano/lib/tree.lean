/- ---- numbers -/
def l2 (x : List UInt8) (p : UInt64) : UInt64 := rd x p + rd x (p + 1) * 256
def l4 (x : List UInt8) (p : UInt64) : UInt64 := l2 x p + l2 x (p + 2) * 65536
/- ---- the tree: 4 bytes a node, a node before what is below it: 0, what it shows, its position (2 bytes); 1: two side by side; 2: one below the other -/
-- behind the tree at p
def skip : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, p => p
  | n + 1, x, p => if rd x p == 0 then p + 4 else skip n x (skip n x (p + 4))
-- where pane f is, counted from p on
def spot : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, p, f => p
  | n + 1, x, p, f => if rd x p != 0 then spot n x (p + 4) f else if f == 0 then p else spot n x (p + 4) (f - 1)
/- ---- the files: 20 bytes each: kind (0 the list itself, 1 clock, 2 picture, 3 text), its name: where and how long, what is in it: where and how long -/
def ent (x : List UInt8) (w : UInt64) : UInt64 := l4 x 516 + 20 * w
def kind (x : List UInt8) (p : UInt64) : UInt64 := l4 x (ent x (rd x (p + 1)))
-- where a things begin that stand in the middle of b
def mid (x : List UInt8) (a b : UInt64) : UInt64 := if a < b then (b - a) / 2 else 0
