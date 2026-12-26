/- Nano/Tests/StructTests: `#guard` checks of the structure prototype (Nano/Parser/StructSpec.lean).  The comparison
with Lean itself is Testing/nano/struct/struct_check.py. -/
import Nano.Parser.StructSpec
import Nano.Expr.ExprSpec
namespace StructTests
open StructSpec

def P : String := "structure P where\n  x : UInt64\n  y : UInt64\n"
def Q : String := "structure Q where\n  a : UInt64\n  b : UInt64\n"
def W : String := "structure W where\n  v : UInt64\n"
def M : String := "def m (x : List UInt8) : List UInt8 := []\n"

/-- lowered, and the unchanged front end (`ExprSpec.emitXs`) accepts the lowered text -/
def acc (s : String) : Bool :=
  match lower s.toUTF8.toList with
  | some b => (match ExprSpec.emitXs b with | .ok _ => true | .error _ => false)
  | none => false
def rej (s : String) : Bool := (lower s.toUTF8.toList).isNone

-- the lowered text: the structure is a tuple type, the constructor / getters / setter are generated defs
#guard lowerStr (P ++ "def f (p : P) : P := { p with y := p.x }\n" ++ M) = some
  ("\ndef s_m0 ( s_a0 : UInt64 ) ( s_a1 : UInt64 ) : ( UInt64 × UInt64 ) := ( ( s_a0 ) , ( s_a1 ) )" ++
   "\ndef s_g0_0 ( s_p : ( UInt64 × UInt64 ) ) : UInt64 := let ( s_0 , s_1 ) := s_p ; s_0" ++
   "\ndef s_u0_1 ( s_p : ( UInt64 × UInt64 ) ) ( s_v : UInt64 ) : ( UInt64 × UInt64 ) := let ( s_0 , s_1 ) := s_p ; ( ( s_0 ) , ( s_v ) )" ++
   "\ndef f ( p : ( UInt64 × UInt64 ) ) : ( UInt64 × UInt64 ) := ( s_u0_1 ( p ) ( ( s_g0_0 p ) ) )" ++
   "\ndef m ( x : List UInt8 ) : List UInt8 := [ ]\n")
-- a text without the extension is unchanged (comments and layout included)
#guard lower "-- c\ndef m (x : List UInt8) : List UInt8 :=\n  []\n".toUTF8.toList = some "-- c\ndef m (x : List UInt8) : List UInt8 :=\n  []\n".toUTF8.toList
-- generated names avoid the text's identifiers
#guard acc (P ++ "def s_m0 (s_p : P) : UInt64 := s_p.x\n" ++ M)
-- accepted forms
#guard acc (P ++ "def f (a : UInt64) : P := ⟨a, a + 1⟩\ndef g (p : P) : UInt64 := p.x + P.y p\n" ++
  "def m (x : List UInt8) : List UInt8 := put [] (g { f (rd x 0) with x := 3 })\n")
#guard acc (P ++ "structure R where\n  p : P\n  z : UInt64\ndef f (r : R) : UInt64 := r.p.x + r.z\n" ++
  "def m (x : List UInt8) : List UInt8 := put [] (f ⟨P.mk 1 2, 3⟩)\n")
#guard acc (W ++ "def f (w : W) : W := { v := w.v + 1 }\n" ++ M)
#guard acc (P ++ "def g : Nat → P → P\n  | 0, p => p\n  | n + 1, p => g n ⟨p.y, p.x + 1⟩\n" ++ M)
-- nominal typing: same shape, different type
#guard rej (P ++ Q ++ "def f (p : P) : Q := p\n" ++ M)
#guard rej (P ++ "def f (p : P) : UInt64 × UInt64 := p\n" ++ M)
#guard rej (P ++ "def f (p : UInt64 × UInt64) : P := p\n" ++ M)
#guard rej (P ++ Q ++ "def g (q : Q) : UInt64 := q.a\ndef f (p : P) : UInt64 := g p\n" ++ M)
#guard rej (P ++ Q ++ "def f (p : P) (q : Q) : P := if p.x < 1 then p else q\n" ++ M)
#guard rej (P ++ Q ++ "def f (q : Q) : UInt64 := q.x\n" ++ M)
#guard rej (P ++ "def f (p : P) : UInt64 := let (a, b) := p; a\n" ++ M)
-- a one-field structure is not its field
#guard rej (W ++ "def f (w : W) : UInt64 := w\n" ++ M)
#guard rej (W ++ "def f (w : W) : UInt64 := w + 1\n" ++ M)
#guard rej (W ++ "def f (w : W) : UInt64 := if w < 3 then 1 else 2\n" ++ M)
#guard rej (W ++ "def f (a : UInt64) : W := a\n" ++ M)
#guard rej (W ++ "def f (a : UInt64) : W := 5\n" ++ M)
-- no expected type; wrong field sets; arity
#guard rej (P ++ "def f (a : UInt64) : UInt64 := let p := ⟨a, a⟩; 1\n" ++ M)
#guard rej (P ++ "def f (a : UInt64) : P := { x := a }\n" ++ M)
#guard rej (P ++ "def f (a : UInt64) : P := { x := a, x := a, y := a }\n" ++ M)
#guard rej (P ++ "def f (a : UInt64) : P := ⟨a, a, a⟩\n" ++ M)
#guard rej (P ++ "def f (a : UInt64) : P := P.mk a\n" ++ M)
-- declarations: recursion, unknown field type, clashes, layout
#guard rej ("structure R where\n  r : R\n" ++ M)
#guard rej ("structure R where\n  r : S\n" ++ M)
#guard rej (P ++ P ++ M)
#guard rej (P ++ "def P : UInt64 := 1\n" ++ M)
#guard rej ("structure P where\n  x : UInt64\n    y : UInt64\n" ++ M)
#guard rej ("structure P where\n  x : UInt64  y : UInt64\n" ++ M)
#guard rej (P ++ "def f (a : UInt64) : P :=\n  { x := a,\ny := a }\n" ++ M)
#guard rej (P ++ "def f (p : P) : UInt64 := p .x\n" ++ M)

end StructTests
