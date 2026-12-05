/- Nano/Expr/EntrySrc: **the entry point on the source**. For every source `src` the compiler accepts
(`emitXs src = .ok o`), every input on which `o`'s `m` has the value `.l v` (and the meaning does not stop at the
capacity), the code compiled from `src` itself finishes with the FULL `CompileCorrect` conclusion (`Finishes`): it
returns, without the out-of-memory flag, `v` in the output block and its length in the length register, every other
byte outside the output prefix and the work block unchanged, the kept registers kept, the machine configured, and halted (no step at the finish).
No decoder and no separate check: `emitXs_slice` gives `InSlice o src`. -/
import Nano.Expr.ChkEmit
namespace ExprSpec
open NanoMain ParSpec Proven.Top Proven.Top.Alloc

/-- the run from `startState` ends in `finishState` as `CompileCorrect` promises, with output `v` -/
def Finishes (machine : Machine) (startState : machine.State) (call : Call) (v : List UInt8)
    (finishState : machine.State) : Prop :=
  Runs machine startState finishState ∧
    (machine.observe finishState).programCounter = call.returnAddress ∧
    (machine.observe finishState).register machine.mapping.status ≠ oomFlag ∧
    readMemory (machine.observe finishState) call.outputAddress v.length = some v ∧
    (machine.observe finishState).register machine.mapping.outputLength = v.length.toUInt64 ∧
    (∀ address, Outside address (call.outputAddress, v.length) → Outside address (call.workAddress, call.workLength) →
      (machine.observe finishState).memory address = (machine.observe startState).memory address) ∧
    KeptRegisters machine startState finishState ∧ machine.configured finishState ∧ Halted machine finishState

theorem entrySrc {machine : Machine} {compile : SrcC → Option CompiledA} (H : CompileCorrect machine compile)
    {src : List UInt8} {o : List (String × X × X)} (hemit : emitXs src = .ok o) {compiled : CompiledA}
    {inp v : List UInt8} {startState : machine.State} {call : Call} (hcomp : compile ⟨src⟩ = some compiled)
    (hin : inp.length < 2 ^ 64) (hc : NoCap src inp) (hev : Ev (progOf o) [.l inp] mainX (.l v))
    (hstart : StartCorrect machine startState call compiled.code inp) (hfit : v.length ≤ call.outputLength)
    (henough : memoryNeeded compiled inp ≤ call.workLength) :
    ∃ finishState, Finishes machine startState call v finishState := by
  have hcomp' : Computes (⟨src⟩ : SrcC) (fun _ : Unit => v) (fun _ => inp) id :=
    fun _ => slice_run (emitXs_slice hemit) hin hc hev
  obtain ⟨fs, h⟩ := H (β := List UInt8) ⟨src⟩ compiled (fun _ : Unit => v) (fun _ => inp) id () startState call hcomp
    hcomp' hstart hfit henough
  exact ⟨fs, h⟩

theorem entrySrc_loaded {machine : Machine} {Xp Wp : machine.State → Nat → Prop} {compile : SrcC → Option CompiledA}
    (H : CompileCorrectLoaded machine Xp Wp compile)
    {src : List UInt8} {o : List (String × X × X)} (hemit : emitXs src = .ok o) {compiled : CompiledA}
    {inp v : List UInt8} {startState : machine.State} {call : Call} (hcomp : compile ⟨src⟩ = some compiled)
    (hin : inp.length < 2 ^ 64) (hc : NoCap src inp) (hev : Ev (progOf o) [.l inp] mainX (.l v))
    (hstart : StartCorrect machine startState call compiled.code inp)
    (hload : LoaderMaps Xp Wp startState call compiled.code) (hfit : v.length ≤ call.outputLength)
    (henough : memoryNeeded compiled inp ≤ call.workLength) :
    ∃ finishState, Finishes machine startState call v finishState := by
  have hcomp' : Computes (⟨src⟩ : SrcC) (fun _ : Unit => v) (fun _ => inp) id :=
    fun _ => slice_run (emitXs_slice hemit) hin hc hev
  obtain ⟨fs, h⟩ := H (β := List UInt8) ⟨src⟩ compiled (fun _ : Unit => v) (fun _ => inp) id () startState call hcomp
    hcomp' hstart hload hfit henough
  exact ⟨fs, h⟩

end ExprSpec
