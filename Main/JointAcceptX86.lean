/- Main/JointAcceptX86: **PROPOSAL, wording to be approved by the owner** (Testing/notes/ACCEPT.md): `JointCloseX86.nano_theorem_x86` from the compiler's answer alone
(`Joint.nano_theorem_compiled_loaded`).  Built by lakefile-x86.toml. -/
import JointAccept
import JointCloseX86
namespace JointCloseX86
open ConLeche SetTheory Bridge Bridge.Real ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc Joint
universe w

/-- the x86-64 compiler compiles only what C accepts (`M`, `X`, `W` in `genOKG_x86`: any machine; the front end does not depend on it) -/
theorem accepts_x86 : Accepts X86K.compileNanoX86 :=
  accepts_gen fun x hx => (X86K.genOKG_x86 (M := Proven.Top.x86K) (X := fun _ _ => True) (W := fun _ _ => True) x hx).1

/-- **the headline theorem on Kraken x86-64, from the compiler's answer alone**.  PROPOSAL. -/
theorem nano_theorem_compiled_x86 (V : Type w) [SetTheory V]
    (src : List UInt8) (compiled : CompiledA) (pre : Array Declaration)
    (h : (X86K.compileNanoX86 (SrcC.mk src) = some compiled) ∧ (PreludeOk V pre)) :
    ∃ o : List (String × X × X), (emitXs src = .ok o) ∧
      (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
        ∀ (input : List UInt8) (startState : Proven.Top.x86K.State) (call : Call),
          ((UsesNat src = true → NoBig src input) ∧
            (StartCorrect Proven.Top.x86K startState call compiled.code input) ∧
            (LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable startState call compiled.code) ∧
            (memoryNeeded compiled input ≤ call.workLength)) →
          ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
            ((out.length ≤ call.outputLength) →
              (∃ finishState, Finishes Proven.Top.x86K startState call out finishState)) := by
  obtain ⟨o, ho, S, hS⟩ := nano_theorem_compiled_loaded V Proven.Top.x86K Proven.Top.X86Executable Proven.Top.X86Writable X86K.compileNanoX86
    X86K.C_correct_release_x86K accepts_x86 src compiled pre h
  exact ⟨o, ho, S, fun input s call a => hS input s call ⟨fun p hp => X86K.never_full_x86K src compiled input s call ⟨h.1, a.2.1, a.2.2.1, a.2.2.2⟩ p hp (noBig_of a.1 p hp), a⟩⟩

#print axioms nano_theorem_compiled_x86

end JointCloseX86
