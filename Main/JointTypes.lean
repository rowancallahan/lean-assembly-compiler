/- Main/JointTypes: **PROPOSAL, wording to be approved by the owner** (Testing/notes/TYPE_REC.md): `nano_theorem_compiled` with the TYPE RECORDS of the program.

nano's theorem speaks about a program in which each structure is a nested pair.  Here `rs` stands beside it: which pair is which structure, with its fields as written
(`TypeRec.Describes`).  How a value of such a type is encoded is not decided (`Encoding.undefined`, Testing/notes/MUST_FIX_TYPE_ENCODING.md); no program needs it, because its input
and output are bytes (`TypeRec.main_bytes`).  `nano_theorem` and `nano_theorem_compiled` are unchanged; this follows from them. -/
import JointAccept
import Nano.Expr.TypeRecP
namespace Joint
open ConLeche SetTheory Bridge Bridge.Real ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc
universe w

/-- **the headline theorem from the compiler's answer, with the program's type records** (machine-generic).  PROPOSAL. -/
theorem nano_theorem_types (V : Type w) [SetTheory V] (machine : Machine) (compile : SrcC → Option CompiledA)
    (H : CompileCorrect machine compile) (hC : Accepts compile)
    (src : List UInt8) (compiled : CompiledA) (pre : Array Declaration)
    (h : (compile (SrcC.mk src) = some compiled) ∧ (PreludeOk V pre)) :
    ∃ (o : List (String × X × X)) (rs : List TypeRec.Rec), (emitXs src = .ok o) ∧
      ((TypeRec.typeRecs src = some rs) ∧ (TypeRec.Describes rs src)) ∧
      (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
        ∀ (input : List UInt8) (startState : machine.State) (call : Call),
          ((NoCap src input) ∧ (UsesNat src = true → NoBig src input) ∧
            (StartCorrect machine startState call compiled.code input) ∧
            (memoryNeeded compiled input ≤ call.workLength)) →
          ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
            ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState)) :=
  TypeRec.with_types (nano_theorem_compiled V machine compile H hC src compiled pre h)
end Joint
