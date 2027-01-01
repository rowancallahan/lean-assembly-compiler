/- Nano/Run/Masked: the masked machine (Nano/Run/ReturnTo) for machines with page permissions: instruction laws and the loader's condition.
`loaded_of_masked`: the compiler theorem on the masked machines gives `CompileCorrectLoaded` on the real one. -/
import Spec.Loader
import Nano.Run.ReturnTo
import Nano.Main.TopOn
import Nano.Run.PermTarget
namespace JT
open Proven Proven.Top Proven.Top.Alloc NanoMain
/-- what the masked machine shows -/
def hide (ret : UInt64) (o : MachineState) : MachineState := { o with memory := fun a => if a = ret then none else o.memory a }
/-- the permission without the return address -/
def notAt {σ : Type} (ret : UInt64) (W : σ → Nat → Prop) (s : σ) (a : Nat) : Prop := (W s a) ∧ (a ≠ ret.toNat)

variable {M : Machine} {X W : M.State → Nat → Prop} {ret : UInt64} {b : Option UInt8}

theorem runs_masked {lo n : Nat} (hr : ¬ (lo ≤ ret.toNat ∧ ret.toNat < lo + n)) {s f : M.State} (h : RunsIn M lo n s f) : Runs (masked M ret b) s f := by
  induction h with
  | stop => exact .stop
  | step hp h _ ih => exact .step (machine := masked M ret b) ((ite_eq_right fun e => hr (by rw [← e]; exact hp)).trans h) ih

theorem goes_masked {n : Nat} {s : M.State} {o : MachineState} (h : GoesIn M X W n s o)
    (hr : ¬ ((M.observe s).programCounter.toNat ≤ ret.toNat ∧ ret.toNat < (M.observe s).programCounter.toNat + n)) (hb : (M.observe s).memory ret = b)
    (ho : o.memory ret = (M.observe s).memory ret) : GoesK (masked M ret b) X (notAt ret W) s (hide ret o) := by
  obtain ⟨t, r, c, e, k1, k2⟩ := h
  subst e
  exact ⟨t, runs_masked hr r, ⟨c, ho.trans hb⟩, rfl, k1, fun a h => ⟨k2 a h.1, h.2⟩⟩

theorem goes_to {M : Machine} {X W : M.State → Nat → Prop} {s : M.State} {o o' : MachineState} (h : GoesK M X W s o) (e : o = o') : GoesK M X W s o' := e ▸ h

theorem shown {o : MachineState} {a : UInt64} {y : UInt8} (h : (hide ret o).memory a = some y) : o.memory a = some y ∧ a ≠ ret := by
  simp only [hide] at h; split at h
  · cases h
  · rename_i e; exact ⟨h, e⟩


/-- the loader's condition on the masked machine: no data block has the return address in it -/
theorem loader_masked {s : M.State} {call : Call} {code input : List UInt8} (h : StartCorrect M s call code input) (hl : LoaderMaps X W s call code) :
    PermLoader (M := masked M call.returnAddress b) X (notAt call.returnAddress W) s call code input := by
  refine ⟨hl.1, fun a ha => ⟨hl.2 a ha, fun e => ?_⟩⟩
  have o := h.returnOutside; simp only [Call.blocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Outside] at o
  obtain ⟨o1, o2, o3, -⟩ := o
  subst e; unfold InBlocks at ha; omega

theorem loaded_of_masked {P : Type} [Program P] {compile : P → Option CompiledA} (hr : M.ramEnd ≤ 2 ^ 64)
    (h : ∀ ret b, CompileCorrectP (masked M ret b) (PermLoader (M := masked M ret b) X (notAt ret W)) compile) : CompileCorrectLoaded M X W compile := by
  intro α β program compiled f ei eo arg s call h1 h2 sc hl h4 h5
  obtain ⟨t, r, a0, a1, a2, a3, a4, a5, a6⟩ := h call.returnAddress _ program compiled f ei eo arg s call h1 h2 (sc.masked hr) (loader_masked sc hl) h4 h5
  exact ⟨t, runsTo_of_masked r a0, a1, read_unmasked (machine := M) t a2, a3, fun a o1 o2 => frame_unmasked rfl a6.2 (a4 a o1 o2), a5, a6.1⟩

theorem runs_loaded_of_masked {P : Type} [Program P] {compile : P → Option CompiledA} (hr : M.ramEnd ≤ 2 ^ 64)
    (h : ∀ ret b, CompileRunsP (masked M ret b) (PermLoader (M := masked M ret b) X (notAt ret W)) compile) : CompileRunsLoaded M X W compile := by
  intro α β program compiled f ei eo arg s call h1 h2 sc hl h4
  obtain ⟨t, r, a0, a4, a1, a5, a6⟩ := h call.returnAddress _ program compiled f ei eo arg s call h1 h2 (sc.masked hr) (loader_masked sc hl) h4
  exact ⟨t, runsTo_of_masked r a0, fun a o1 o2 => frame_unmasked rfl a6.2 (a4 a o1 o2), a1, a5, a6.1⟩
end JT
