/- Broken compilers that OUR SPECIFICATION allows. Each theorem here is a hole or an oddity for the owner to judge. -/
import Spec.Loader
open Proven.Top Proven.Top.Alloc
namespace Weird

/-- 1. A compiler that refuses every program is "correct". -/
theorem refuses_all {P : Type} [Program P] (machine : Machine) : CompileCorrect machine (fun _ : P => none) := by
  intro _ _ _ _ _ _ _ _ _ _ h; cases h

/-- 2. ANY code at all is "correct" if the compiler claims that it needs more memory than the machine has. -/
theorem any_code {P : Type} [Program P] (machine : Machine) (code : P → List UInt8) :
    CompileCorrect machine (fun p => some ⟨code p, 1, fun _ => [.alloc (machine.ramEnd + 1)]⟩) := by
  intro _ _ _ compiled _ _ _ _ start call h _ hs _ hm
  cases h
  have := hs.inRam (call.workAddress, call.workLength) (by simp [Call.blocks])
  simp [memoryNeeded, peak, inUse] at hm this
  omega

/-- 3. ... and so it is on machines with a loader (ARM). -/
theorem any_code_loaded {P : Type} [Program P] (machine : Machine) (X W : machine.State → Nat → Prop) (code : P → List UInt8) :
    CompileCorrectLoaded machine X W (fun p => some ⟨code p, 1, fun _ => [.alloc (machine.ramEnd + 1)]⟩) := by
  intro _ _ _ compiled _ _ _ _ start call h _ hs _ _ hm
  cases h
  have := hs.inRam (call.workAddress, call.workLength) (by simp [Call.blocks])
  simp [memoryNeeded, peak, inUse] at hm this
  omega

/-- 4. No start state with an instruction or any byte at the return address is a correct start: on a real computer memory is there, so the theorem's stop ("nothing to run at the return address") is a picture, not a real state. -/
theorem real_return {machine : Machine} {s : machine.State} {call : Call} {code input : List UInt8} {b : UInt8}
    (h : (machine.observe s).memory call.returnAddress = some b) : ¬ StartCorrect machine s call code input :=
  fun hs => by have := hs.returnAbsent; simp [h] at this


#print axioms any_code
#print axioms any_code_loaded
end Weird
