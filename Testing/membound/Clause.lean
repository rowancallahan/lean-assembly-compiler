/- Testing/membound/Clause: PROPOSED lines for the end of Spec/Alloc.lean, exactly as they would stand there.  Nothing in
Spec/ is changed.  Only Spec is imported: no word of nano. -/
import Spec.Alloc

namespace Proven.Top.Alloc

/-- a program that a compiler has to serve: its text, and what it means in plain Lean -/
structure NamedProgram where
  text : String
  meaning : List UInt8 → List UInt8

/-- the input, unchanged -/
def copyProgram : NamedProgram where
  text := "def f : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => f n x (i + 1) (put o (rd x i))
def m (x : List UInt8) : List UInt8 := f (len' x) x 0 []"
  meaning input := input

/-- ASCII lower-case letters made upper case -/
def upperProgram : NamedProgram where
  text := "def f : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => f n x (i + 1) (put o (if 96 < rd x i then if rd x i < 123 then rd x i - 32 else rd x i else rd x i))
def m (x : List UInt8) : List UInt8 := f (len' x) x 0 []"
  meaning input := input.map fun b => if 97 ≤ b ∧ b ≤ 122 then b - 32 else b

/-- one byte: the sum of the input bytes, modulo 256 -/
def sumProgram : NamedProgram where
  text := "def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)
def m (x : List UInt8) : List UInt8 := put [] (f (len' x) x 0 0)"
  meaning input := [input.foldl (· + ·) 0]

/-- one byte: the first input byte (0 if there is none) plus 6, modulo 256 -/
def firstPlusSixProgram : NamedProgram where
  text := "def a (p q : UInt64) : UInt64 := p + q * 3
def m (x : List UInt8) : List UInt8 := put [] (a (rd x 0) 2)"
  meaning input := [input.headD 0 + 6]

def named : List NamedProgram := [copyProgram, upperProgram, sumProgram, firstPlusSixProgram]

/-- work memory that must be enough for a named program: 64 KiB and 64 bytes for each input byte -/
def memoryRoom (inputLength : Nat) : Nat := 65536 + 64 * inputLength

/-- every named program means what it says, is compiled, and runs within `memoryRoom` -/
def CompileServes {P : Type} [Program P] (compile : P → Option CompiledA) (ofText : List UInt8 → P) : Prop :=
  ∀ p ∈ named,
    (∀ input, input.length ≤ maxInput → Program.run (ofText p.text.toUTF8.toList) input = some (p.meaning input)) ∧
    ∃ compiled, compile (ofText p.text.toUTF8.toList) = some compiled ∧
      ∀ input, input.length ≤ maxInput → memoryNeeded compiled input ≤ memoryRoom input.length

end Proven.Top.Alloc
