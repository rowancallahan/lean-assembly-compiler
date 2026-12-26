/- Nano/Main/StructTop: PROTOTYPE (Testing/notes/PROTO_STRUCT.md).  Structure texts as source programs: the meaning of a
text with structures is DEFINED as the meaning of its lowering (`StructSpec.lower`, Nano/Parser/StructSpec.lean: trusted,
DECISIONS_TYPES D2 / D3), and it is compiled by lowering it and compiling the result with C.  `compileS_correct`: any
`CompileCorrect` of `compileC` carries over to `compileS`, so the proved chain (and the headline, through `H`) applies
to structure texts as it does to plain ones.  Nothing here is proved ABOUT the lowering. -/
import Nano.Main.Compile
import Nano.Parser.StructSpec
namespace NanoMain
open Proven.Top Proven.Top.Alloc

/-- a source text that may declare structures -/
structure SrcS where
  text : List UInt8

/-- **the meaning of a structure text**: the meaning (`srcRun`) of its lowering -/
noncomputable def srcRunS (s : SrcS) (inp : List UInt8) : Option (List UInt8) :=
  (StructSpec.lower s.text).bind fun (low : List UInt8) => srcRun ⟨low⟩ inp

noncomputable instance : Program SrcS := ⟨srcRunS⟩

/-- **compiling a structure text**: lower it, then C -/
noncomputable def compileS (s : SrcS) : Option CompiledA :=
  (StructSpec.lower s.text).bind fun (low : List UInt8) => compileC ⟨low⟩

/-- a text that does not use the extension (no `structure` word, none of `. { } ⟨ ⟩`) is its own lowering -/
theorem lower_plain (src : List UInt8) (pts : List StructSpec.PT)
    (hl : StructSpec.lexS (src.length + 1) src none 0 0 [] = some pts)
    (hu : StructSpec.usesStruct (pts.map (·.t)) = false) : StructSpec.lower src = some src := by
  simp [StructSpec.lower, hl, hu]

/-- correctness of C on plain texts gives correctness on structure texts -/
theorem compileS_correct (machine : Machine) (H : CompileCorrect machine compileC) :
    CompileCorrect machine compileS := by
  intro α β program compiled f encodeInput encodeOutput argument startState call hc hcomp
  unfold compileS at hc
  cases hlow : StructSpec.lower program.text with
  | none => rw [hlow] at hc; cases hc
  | some low =>
    rw [hlow] at hc
    refine H (⟨low⟩ : SrcC) compiled f encodeInput encodeOutput argument startState call hc ?_
    intro a
    have h := hcomp a
    simp only [Program.run, srcRunS, hlow, Option.bind_some] at h
    exact h

end NanoMain
