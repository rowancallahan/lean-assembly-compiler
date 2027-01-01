/- Main/AcceptPin: the statements of the coverage theorems, written out a second time (Testing/scripts/main_checks.sh, step joint).
`#print axioms` does not show a new hypothesis; here a changed statement does not type-check.  Change this file only with the owner's approval. -/
import JointAccept
namespace Joint
open ConLeche SetTheory Bridge Bridge.Real ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc
universe w

example (x : List UInt8) (hx : x.length ≤ 2 ^ 20) (h : NanoMain.mC x ≠ []) : ∃ o, emitXs x = .ok o :=
  emitXs_of_accept x hx h

example {s : SrcC} {code : Proven.Top.Alloc.CompiledA} (h : compileC s = some code) : ∃ o, emitXs s.text = .ok o :=
  emitXs_of_compile h

example (compile : SrcC → Option CompiledA) : Accepts compile =
    ∀ (s : SrcC) (compiled : CompiledA), compile s = some compiled → (mC s.text ≠ []) ∧ (s.text.length ≤ 2 ^ 20) := rfl
example : Accepts compileC := accepts_C
example (M : Machine) (X W : M.State → Nat → Prop) : Accepts compileNano := accepts_nano M X W

example (V : Type w) [SetTheory V] (machine : Machine) (compile : SrcC → Option CompiledA)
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
            ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState)) :=
  nano_theorem_compiled V machine compile H hC src compiled pre h

example (V : Type w) [SetTheory V] (machine : Machine) (Xp Wp : machine.State → Nat → Prop)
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
            ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState)) :=
  nano_theorem_compiled_loaded V machine Xp Wp compile H hC src compiled pre h

end Joint
