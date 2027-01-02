/- mm_code.lean: the code `C.t524` against the rule `SmlSpec.mm` on 60,000 random texts, verdict and words (half a minute): lean --run.  UNPROVEN test glue. -/
import Nano.Lexer.Sml3
import Nano.Lexer.SmlSpec
open SmlSpec
def MIN : W := OpSpec.ident [109,105,110]
def MAX : W := OpSpec.ident [109,97,120]
def nm (k : Nat) : W := [14,1,(97+k).toUInt64,0]
def rnd (g : StdGen) (n : Nat) : Nat × StdGen := randNat g 0 (n-1)
partial def ex (g : StdGen) (d : Nat) : List W × StdGen := Id.run do
  let (k, g) := rnd g 20
  let (a, g) := rnd g 5
  if d = 0 ∨ k < 4 then return ([nm a], g)
  if k = 4 then return ([[5,3,0,0,0,0,0,0,0]], g)
  let (A, g) := ex g (d-1); let (B, g) := ex g (d-1)
  if k < 7 then return (A ++ [[40]] ++ B, g)
  if k = 7 then return ([nm a, [6]] ++ A ++ [[7]], g)
  if k = 8 then return ([[6]] ++ A ++ [[15]] ++ B ++ [[7]], g)
  if k = 9 then return ([[2], nm a, [9]] ++ A ++ [[13]] ++ B, g)
  let op (x : List W) : List W := if x.length = 1 then x else [[6]] ++ x ++ [[7]]
  return ([if a < 3 then MIN else MAX] ++ op A ++ op B, g)
def mut' (g : StdGen) (l : List W) : List W × StdGen := Id.run do
  let (k, g) := rnd g 4
  let (i, g) := rnd g (l.length+1)
  let (c, g) := rnd g 14
  let w := ([[2],[6],[7],[9],[13],[15],[30],[31],[55],[8],nm 0,MIN,MAX,[44]] : List W)[c]!
  return (if k = 0 then l.take i ++ [w] ++ l.drop i else if k = 1 then l.eraseIdx i else if k = 2 then l.set i w else l, g)
def code (l : List W) : W := let t := l.flatten; C.t524 16777216 t 0 0 [0, t.length.toUInt64, 0, 0, 0] 0 [255]
def main : IO Unit := do
  let mut g := mkStdGen 7; let mut ok := 0; let mut no := 0; let mut ch := 0
  for i in List.range 60000 do
    let (l, g1) := ex g 6; let (l, g2) := (if i % 2 = 0 then mut' g1 l else (l, g1)); let (l, g3) := (if i % 4 = 0 then mut' g2 l else (l, g2)); g := g3
    let s := (mm (l.length + 1) [] l).map List.flatten; let c := code l
    match s with
    | some w => ok := ok + 1; if w ≠ l.flatten then ch := ch + 1
                if c ≠ 255 :: w then IO.println s!"DIFF {l}\n rule {w}\n code {c}"; return
    | none => no := no + 1; if c ≠ [] then IO.println s!"CODE ACCEPTS {l}"; return
  IO.println s!"mm: {ok} texts the same (changed {ch}), {no} refused"
