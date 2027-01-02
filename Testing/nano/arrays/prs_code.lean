/- prs_code.lean: the code `C.t552` against the rule `SmlSpec.prs` on 60,000 random texts with brackets, tuples and lets, and the whole stage `C.t545` against `SmlSpec.sml` on the same texts
behind a def with a tuple type (half a minute): lean --run.  UNPROVEN test glue. -/
import Nano.Lexer.Sml
import Nano.Lexer.SmlSpec
open SmlSpec
def nm (k : Nat) : W := [14,1,(97+k).toUInt64,0]
def rnd (g : StdGen) (n : Nat) : Nat × StdGen := randNat g 0 (n-1)
def names (g : StdGen) (n : Nat) : List W × StdGen := Id.run do
  let mut o : List W := []; let mut g := g
  for i in List.range n do let (k, g1) := rnd g 5; g := g1; o := o ++ (if i = 0 then [] else [[15]]) ++ [if k = 4 then [14,1,95,0] else nm k]
  return (o, g)
partial def E (g : StdGen) (d : Nat) : List W × StdGen := Id.run do
  let (k, g) := rnd g 15
  if d = 0 ∨ k < 4 then return ([nm k], g)
  let (A, g) := E g (d-1); let (B, g) := E g (d-1); let (C, g) := E g (d-1)
  if k < 7 then return ([[6]] ++ A ++ [[15]] ++ B ++ [[7]], g)
  if k = 7 then return ([[6]] ++ A ++ [[15]] ++ B ++ [[15]] ++ C ++ [[7]], g)
  if k = 8 then return ([[30]] ++ A ++ [[15]] ++ B ++ [[31]], g)
  if k = 9 then return ([[102]] ++ A ++ [[15]] ++ B ++ [[103]], g)
  if k = 10 then return ([[6]] ++ A ++ [[7]], g)
  if k = 11 then return ([[2], nm 0, [9]] ++ A ++ [[13]] ++ B, g)
  let (n, g) := rnd g 3; let (N, g) := names g (n + 2)
  if k = 12 then return ([[18], [6]] ++ N ++ [[7], [19]] ++ A, g)
  return ([[2], [6]] ++ N ++ [[7], [9]] ++ A ++ [[13]] ++ B, g)
def mut' (g : StdGen) (l : List W) : List W × StdGen := Id.run do
  let (k, g) := rnd g 4
  let (i, g) := rnd g (l.length+1)
  let (c, g) := rnd g 14
  let w := ([[2],[6],[7],[9],[13],[15],[18],[19],[30],[31],nm 0,nm 1,[101],[100]] : List W)[c]!
  return (if k = 0 then l.take i ++ [w] ++ l.drop i else if k = 1 then l.eraseIdx i else if k = 2 then l.set i w else l, g)
def main : IO Unit := do
  let mut g := mkStdGen 11; let mut ch := 0; let mut no := 0; let mut sm := 0
  for i in List.range 60000 do
    let (l0, g1) := E g 4; g := g1; let mut l := l0
    if i % 2 = 0 then let (l1, g1) := mut' g l; l := l1; g := g1
    let s := (prs (l.length + 1) [] l).map List.flatten
    if s = none then no := no + 1 else if s ≠ some l.flatten then ch := ch + 1
    let c := C.t552 16777216 l.flatten l.flatten.length.toUInt64 0 [0, 2, 0] 0 []
    if l ≠ [] ∧ c ≠ s.getD [] then IO.println s!"DIFF {l}\n rule {s}\n code {c}"; return
    let t := [[1], nm 7, [8], [3], [16], [113], [9]] ++ l
    let r := sml t.flatten
    if r ≠ none then sm := sm + 1
    if C.t545 t.flatten ≠ r.getD [] then IO.println s!"DIFF whole {t}\n rule {r}\n code {C.t545 t.flatten}"; return
  IO.println s!"prs: 60000 texts the same, {ch} changed, {no} refused; whole stage: the same, {sm} taken"
