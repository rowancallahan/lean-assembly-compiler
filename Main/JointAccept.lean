/- Main/JointAccept: **PROPOSAL, wording to be approved by the owner** (Testing/notes/ACCEPT.md): `nano_theorem` for a reader who only has the compiler.

`Joint.nano_theorem` asks for `emitXs src = .ok o`, a fact about the reference front end, not about the compiler.  Here the only fact about the program is that the
compiler made code for it: `compile ⟨src⟩ = some compiled`.  The term `o` is then in the conclusion: there is one, `emitXs` computes it, and the rest is said of it.
The step in between is `ExprSpec.emitXs_of_accept` (Nano/Expr/AcceptP.lean).  `nano_theorem` is unchanged; these theorems follow from it.

`compile` is any compiler here, so one more premise links it to nano's front end: `Accepts compile` (what it compiles, C accepts too).  It is proved below for `compileC`
(RISC-V) and for every `compileGen gen` whose generator is correct (`GenOKG`: the two native back ends), so it does not appear in the theorems for the machines. -/
import Joint
import Nano.Expr.AcceptP
import Nano.Main.NativeRelease
namespace Joint
open ConLeche SetTheory Bridge Bridge.Real ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc
universe w

/-- what `compile` compiles, nano's own compiler C accepts too (and the text has at most 1 MiB) -/
def Accepts (compile : SrcC → Option CompiledA) : Prop :=
  ∀ (s : SrcC) (compiled : CompiledA), compile s = some compiled → (mC s.text ≠ []) ∧ (s.text.length ≤ 2 ^ 20)

theorem accepts_C : Accepts compileC := fun s compiled h => by
  unfold compileC at h; split at h
  · assumption
  · cases h

theorem accepts_gen {gen : List UInt8 → List UInt8} (hg : ∀ (x : List UInt8), gen x ≠ [] → mC x ≠ []) : Accepts (compileGen gen) := fun s compiled h => by
  unfold compileGen at h; split at h
  · rename_i hc; exact ⟨hg _ hc.1, hc.2⟩
  · cases h

/-- the ARM back end (`M`, `X`, `W`: any machine; the front end does not depend on it) -/
theorem accepts_nano (M : Machine) (X W : M.State → Nat → Prop) : Accepts compileNano :=
  accepts_gen fun x hx => (genOKG_nano (M := M) (X := X) (W := W) JT.stepOK x hx).1

/-- **the headline theorem, from the compiler's answer alone** (machine-generic).  PROPOSAL. -/
theorem nano_theorem_compiled (V : Type w) [SetTheory V] (machine : Machine) (compile : SrcC → Option CompiledA)
    (H : CompileCorrect machine compile) (hC : Accepts compile)
    (src : List UInt8) (compiled : CompiledA) (pre : Array Declaration)
    (h : (compile (SrcC.mk src) = some compiled) ∧ (PreludeOk V pre)) :
    ∃ o : List (String × X × X), (emitXs src = .ok o) ∧
      (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
        ∀ (input : List UInt8) (startState : machine.State) (call : Call),
          ((NoCap src input) ∧ (UsesNat src = true → NoBig src input) ∧
            (StartCorrect machine startState call compiled.code input) ∧
            (memoryNeeded compiled input ≤ call.workLength)) →
          ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
            ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState)) := by
  obtain ⟨hm, hl⟩ := hC _ _ h.1
  obtain ⟨o, ho⟩ := emitXs_of_accept src hl hm
  obtain ⟨S, hS⟩ := nano_theorem V machine compile H src o pre ⟨ho, h.2⟩
  exact ⟨o, ho, S, fun input s call hr => hS compiled input s call ⟨h.1, hr⟩⟩

/-- **the same with a loader contract** (the machines with code pages: ARM, x86-64).  PROPOSAL. -/
theorem nano_theorem_compiled_loaded (V : Type w) [SetTheory V] (machine : Machine) (Xp Wp : machine.State → Nat → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileCorrectLoaded machine Xp Wp compile) (hC : Accepts compile)
    (src : List UInt8) (compiled : CompiledA) (pre : Array Declaration)
    (h : (compile (SrcC.mk src) = some compiled) ∧ (PreludeOk V pre)) :
    ∃ o : List (String × X × X), (emitXs src = .ok o) ∧
      (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
        ∀ (input : List UInt8) (startState : machine.State) (call : Call),
          ((NoCap src input) ∧ (UsesNat src = true → NoBig src input) ∧
            (StartCorrect machine startState call compiled.code input) ∧
            (LoaderMaps Xp Wp startState call compiled.code) ∧ (memoryNeeded compiled input ≤ call.workLength)) →
          ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
            ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState)) := by
  obtain ⟨hm, hl⟩ := hC _ _ h.1
  obtain ⟨o, ho⟩ := emitXs_of_accept src hl hm
  obtain ⟨S, hS⟩ := nano_theorem_loaded V machine Xp Wp compile H src o pre ⟨ho, h.2⟩
  exact ⟨o, ho, S, fun input s call hr => hS compiled input s call ⟨h.1, hr⟩⟩

end Joint
