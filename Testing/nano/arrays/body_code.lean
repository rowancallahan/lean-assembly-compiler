/- body_code.lean: the code `C.t519` against the rule `SmlSpec.body` on 60,000 random texts, verdict and words (half a minute): lean --run.  UNPROVEN test glue. -/
import Nano.Lexer.Sml2
import Nano.Lexer.SmlSpec
open SmlSpec
def nm (k : Nat) : W := if k = 9 then [14,1,95,0] else if k = 8 then DsSpec.MATCH else [14,1,(97+k).toUInt64,0]
/-- random texts made of pieces -/
def rnd (g : StdGen) (n : Nat) : Nat × StdGen := randNat g 0 (n-1)
partial def ex (g : StdGen) (d : Nat) : List W × StdGen := Id.run do
  let (k, g) := rnd g 16
  let (a, g) := rnd g 5
  if d = 0 ∨ k < 4 then return ([nm a], g)
  if k = 4 then return ([[5,3,0,0,0,0,0,0,0]], g)
  let (A, g) := ex g (d-1); let (B, g) := ex g (d-1)
  if k < 8 then return (A ++ [[60]] ++ B, g)
  if k = 8 then return (A ++ [[64]] ++ B, g)
  if k = 9 then return ([[66]] ++ A, g)
  if k = 10 then return ([[32]] ++ A ++ [[33]] ++ B, g)
  let (r, g) := go' g (d-1)
  if k = 11 then return ([[6]] ++ A ++ [[15]] ++ r ++ [[7]], g)
  return ([[6]] ++ r ++ [[7]], g)
where go' (g : StdGen) (d : Nat) : List W × StdGen := Id.run do
  let (k, g) := rnd g 7
  let (E, g) := ex g d
  if d = 0 ∨ k = 0 then return (E, g)
  let (r, g) := go' g (d-1)
  if k < 4 then
    let (c, g) := rnd g 4
    let (u, g) := rnd g 4
    let use := match u with | 0 => [[32], nm c, [33]] | 1 => [nm c, [64]] | 2 => [[66], nm c, [65]] | _ => []
    return ([[2], nm c, [9]] ++ E ++ [[13]] ++ use ++ r, g)
  let mut ns : List W := []; let mut g := g
  let (m, g') := rnd g 5; g := g'
  for i in List.range (m+1) do
    let (c, g') := rnd g 14; g := g'
    ns := ns ++ (if i = 0 then [] else [[15]]) ++ [nm (if c > 9 then i else if c = 8 then 7 else c)]
  return ([[2],[6]] ++ ns ++ [[7],[9]] ++ E ++ [[13]] ++ r, g)
def mut' (g : StdGen) (l : List W) : List W × StdGen := Id.run do
  let (k, g) := rnd g 4
  let (i, g) := rnd g (l.length+1)
  let (c, g) := rnd g 14
  let w := ([[2],[6],[7],[9],[13],[15],[30],[31],[33],[64],nm 0,nm 8,[1],[20]] : List W)[c]!
  return (if k = 0 then l.take i ++ [w] ++ l.drop i else if k = 1 then l.eraseIdx i else if k = 2 then l.set i w else l, g)
def code (l : List W) : W := let t := l.flatten; C.t519 16777216 t 0 [0, t.length.toUInt64, 0] 0 [255]
def main : IO Unit := do
  let mut g := mkStdGen 7; let mut ok := 0; let mut no := 0; let mut ch := 0
  for i in List.range 60000 do
    let (l, g1) := ex.go' g 5; let (l, g2) := mut' g1 l; let (l, g3) := (if i % 3 = 0 then mut' g2 l else (l, g2)); g := g3
    let s := (body (l.length + 1) l).map List.flatten; let c := code l
    match s with
    | some w => ok := ok + 1; if w ≠ l.flatten then ch := ch + 1
                if c ≠ 255 :: w then IO.println s!"DIFF {l}\n spec {w}\n code {c}"; return
    | none => no := no + 1; if c ≠ [] then IO.println s!"CODE ACCEPTS {l}"; return
  IO.println s!"taken {ok} (changed {ch}), refused {no}"
