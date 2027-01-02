/- ty_code.lean: the code `C.t537` against the rules `SmlSpec.nomT` and `tups` on 40,000 random texts with types: words (half a minute): lean --run.  UNPROVEN test glue. -/
import Nano.Lexer.Sml
import Nano.Lexer.SmlSpec
open SmlSpec
def nm (k : Nat) : W := [14,1,(97+k).toUInt64,0]
def rnd (g : StdGen) (n : Nat) : Nat × StdGen := randNat g 0 (n-1)
partial def T (g : StdGen) (d : Nat) : List W × StdGen := Id.run do
  let (k, g) := rnd g 16
  if d = 0 ∨ k < 7 then return (([[[3]], [[113]], [[37],[38]], [[36]], [nm 0], [nm 1], [[96]]] : List (List W))[k % 7]!, g)
  let (A, g) := T g (d-1)
  if k = 7 then return ([[6]] ++ A ++ [[7]], g)
  if k = 8 then return ([OP, [6]] ++ A ++ [[7]], g)
  if k = 9 then return ([OP] ++ A, g)
  let (B, g) := T g (d-1)
  return (if k < 12 then [[6]] ++ A ++ [[16]] ++ B ++ [[7]] else A ++ [[16]] ++ B, g)
def decl (g : StdGen) : List W × StdGen := Id.run do
  let (k, g) := rnd g 4; let mut o : List W := [([[1],[1],[105],[107]] : List W)[k]!, nm k]; let mut g := g
  let (m, g1) := rnd g 4; g := g1
  for _ in List.range m do
    let (d, g1) := rnd g1 3; let (A, g2) := T g d; let (c, g3) := rnd g2 3; g := g3
    o := o ++ (if c = 0 then [[6], nm 0, [8]] ++ A ++ [[7]] else if c = 1 then [[8]] ++ A ++ [[17]] else [[17]] ++ A ++ [[9]])
  return (o, g)
def mut' (g : StdGen) (l : List W) : List W × StdGen := Id.run do
  let (k, g) := rnd g 4
  let (i, g) := rnd g (l.length+1)
  let (c, g) := rnd g 14
  let w := ([[2],[6],[7],[9],[16],[17],[37],[38],[113],[8],nm 0,OP,[1],[3]] : List W)[c]!
  return (if k = 0 then l.take i ++ [w] ++ l.drop i else if k = 1 then l.eraseIdx i else if k = 2 then l.set i w else l, g)
def main : IO Unit := do
  let mut g := mkStdGen 7; let mut ch := 0; let mut two := 0
  for i in List.range 40000 do
    let mut l : List W := []; let (m, g1) := rnd g 4; g := g1
    for _ in List.range (m + 1) do let (d, g1) := decl g; g := g1; l := l ++ d
    if i % 2 = 0 then let (l1, g1) := mut' g l; l := l1; g := g1
    let s := (if nomT l then tups (l.length + 1) [] l else l)
    if s ≠ l then ch := ch + 1
    if (s.filter (· == [106])).length > 2 then two := two + 1
    let c := (C.t537 l.flatten).1
    if c ≠ s.flatten then IO.println s!"DIFF {l}\n rule {s}\n code {c}"; return
  IO.println s!"ty: 40000 texts the same, {ch} changed, {two} with three structures or more"
