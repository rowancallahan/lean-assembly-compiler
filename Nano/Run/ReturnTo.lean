/- Nano/Run/ReturnTo: **a machine that stops at the return address.**  The compiler's proofs are about whole runs (`Runs`); the theorems say that a run arrives at the return address for the
first time (`RunsTo`), where memory may exist.  `masked`: the machine that cannot run at `ret` and shows no byte there.  The compiler is proved on it, and `runsTo_of_masked` gives the run on
the real machine: a program that ran through the return address, or read or wrote it, would not be correct on the masked one.  `RunsIn`: runs that stay in a range of addresses. -/
import Spec.Alloc

namespace Proven.Top
theorem RunsTo.runs {machine : Machine} {a : UInt64} {s f : machine.State} (h : RunsTo machine a s f) : (Runs machine s f) ∧ (machine.observe f).programCounter = a := by
  induction h with
  | stop h => exact ⟨.stop, h⟩
  | step _ h _ ih => exact ⟨.step h ih.1, ih.2⟩

/-- **there is only one arrival**: the state that a theorem gives is the one that the caller sees, also if the machine could go on from there -/
theorem RunsTo.unique {machine : Machine} {a : UInt64} {s f g : machine.State} (h : RunsTo machine a s f) (h' : RunsTo machine a s g) : f = g := by
  induction h with
  | stop e =>
    cases h' with
    | stop _ => rfl
    | step n _ _ => exact absurd e n
  | step n e _ ih =>
    cases h' with
    | stop e' => exact absurd e' n
    | step _ e' h' => rw [e] at e'; cases e'; exact ih h'
theorem mapM_shows {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ x ∈ l, (f x).isSome
  | [], _, _, _, h => by simp at h
  | a :: l, r, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, h1, z, h2, -⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [h1]; rfl
    · exact mapM_shows h2 x hx
theorem mapM_eq_of {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by simp only [List.mapM_cons]; rw [h a List.mem_cons_self, mapM_eq_of fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- **what the caller finds**: a block outside the output and the work block (the caller's next instructions, the code, the input) reads as before.  `h`: the frame of any of the statements -/
theorem read_kept {o o' : MachineState} {call : Call} {n : Nat} (h : ∀ a, Outside a (call.outputAddress, n) → Outside a (call.workAddress, call.workLength) → o'.memory a = o.memory a)
    {x : UInt64} {m : Nat} (hx : x.toNat + m ≤ 2 ^ 64) (h1 : Apart (x, m) (call.outputAddress, n)) (h2 : Apart (x, m) (call.workAddress, call.workLength)) :
    readMemory o' x m = readMemory o x m := by
  unfold readMemory
  refine mapM_eq_of fun i hi => ?_
  have hi := List.mem_range.1 hi
  have e : (x + i.toUInt64).toNat = x.toNat + i := by rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  simp only [Apart] at h1 h2
  exact h _ (by simp only [Outside, e]; omega) (by simp only [Outside, e]; omega)

/-! ## the masked machine -/
/-- `machine`, but it stops at `ret` and shows no byte there; `b`: the byte that is really there, which `configured` keeps -/
def masked (machine : Machine) (ret : UInt64) (b : Option UInt8) : Machine where
  State := machine.State
  step s := if (machine.observe s).programCounter = ret then none else machine.step s
  observe s := { machine.observe s with memory := fun a => if a = ret then none else (machine.observe s).memory a }
  configured s := machine.configured s ∧ (machine.observe s).memory ret = b
  mapping := machine.mapping
  ramStart := machine.ramStart
  ramEnd := machine.ramEnd
  returnAlignment := machine.returnAlignment

theorem runsTo_of_masked {machine : Machine} {ret : UInt64} {b : Option UInt8} : ∀ {s f : (masked machine ret b).State}, Runs (masked machine ret b) s f →
    (machine.observe f).programCounter = ret → RunsTo machine ret s f
  | _, _, .stop, hf => .stop hf
  | s, _, .step h1 h2, hf => by
    by_cases e : (machine.observe s).programCounter = ret
    · cases (ite_eq_left e).symm.trans h1
    · exact .step e ((ite_eq_right e).symm.trans h1) (runsTo_of_masked h2 hf)

theorem masked_mem {machine : Machine} {ret : UInt64} {b : Option UInt8} (s : machine.State) {a : UInt64} (h : a ≠ ret) :
    ((masked machine ret b).observe s).memory a = (machine.observe s).memory a := ite_eq_right h

theorem ne_of_outside {ret x : UInt64} {n i : Nat} (h : Outside ret (x, n)) (hi : i < n) (hx : x.toNat + n ≤ 2 ^ 64) : x + i.toUInt64 ≠ ret := by
  intro e; subst e; unfold Outside at h
  have : (x + i.toUInt64).toNat = x.toNat + i := by
    rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  simp only [this] at h; omega

theorem masked_read {machine : Machine} {ret : UInt64} {b : Option UInt8} (s : machine.State) {x : UInt64} {n : Nat} (h : Outside ret (x, n)) (hx : x.toNat + n ≤ 2 ^ 64) :
    readMemory ((masked machine ret b).observe s) x n = readMemory (machine.observe s) x n := by
  unfold readMemory
  exact mapM_eq_of fun i hi => masked_mem s (ne_of_outside h (List.mem_range.1 hi) hx)

theorem read_unmasked {machine : Machine} {ret : UInt64} {b : Option UInt8} (s : machine.State) {x : UInt64} {n : Nat} {l : List UInt8}
    (h : readMemory ((masked machine ret b).observe s) x n = some l) : readMemory (machine.observe s) x n = some l := by
  rw [← h]; unfold readMemory at h ⊢
  refine mapM_eq_of fun i hi => (masked_mem s fun e => ?_).symm
  have := mapM_shows h i hi
  rw [e] at this; simp [masked] at this

/-- a correct start is one on the masked machine -/
theorem _root_.Proven.Top.StartCorrect.masked {machine : Machine} (hr : machine.ramEnd ≤ 2 ^ 64) {s : machine.State} {call : Call} {code input : List UInt8} (h : StartCorrect machine s call code input) :
    StartCorrect (masked machine call.returnAddress ((machine.observe s).memory call.returnAddress)) s call code input := by
  have out : ∀ x n, (x, n) ∈ call.blocks (machine.observe s).programCounter code.length → Outside call.returnAddress (x, n) ∧ x.toNat + n ≤ 2 ^ 64 := fun x n hm =>
    ⟨h.returnOutside _ hm, Nat.le_trans (h.inRam _ hm).2 hr⟩
  obtain ⟨i1, i2⟩ := out call.inputAddress call.inputLength (by simp [Call.blocks])
  obtain ⟨o1, o2⟩ := out call.outputAddress call.outputLength (by simp [Call.blocks])
  obtain ⟨w1, w2⟩ := out call.workAddress call.workLength (by simp [Call.blocks])
  obtain ⟨c1, c2⟩ := out (machine.observe s).programCounter code.length (by simp [Call.blocks])
  rw [h.inputLength] at i1 i2
  exact { h with
    configured := ⟨h.configured, rfl⟩
    codeLoaded := (masked_read s c1 c2).trans h.codeLoaded
    inputLoaded := (masked_read s i1 i2).trans h.inputLoaded
    outputPresent := fun i hi => by rw [masked_mem s (ne_of_outside o1 hi o2)]; exact h.outputPresent i hi
    workPresent := fun i hi => by rw [masked_mem s (ne_of_outside w1 hi w2)]; exact h.workPresent i hi }

/-- the frame, with the byte at the return address -/
theorem frame_unmasked {machine : Machine} {ret : UInt64} {b : Option UInt8} {s f : machine.State} (hs : (machine.observe s).memory ret = b)
    (hf : (machine.observe f).memory ret = b) {a : UInt64} (h : ((masked machine ret b).observe f).memory a = ((masked machine ret b).observe s).memory a) :
    (machine.observe f).memory a = (machine.observe s).memory a := by
  by_cases e : a = ret
  · rw [e, hs, hf]
  · rwa [masked_mem f e, masked_mem s e] at h

/-- where the machine stops at `ret`, a run to `ret` arrives there for the first time -/
theorem runsTo_of_runs {machine : Machine} {ret : UInt64} (hH : ∀ s, (machine.observe s).programCounter = ret → machine.step s = none) {s f : machine.State} (h : Runs machine s f) (hf : (machine.observe f).programCounter = ret) :
    RunsTo machine ret s f := by
  induction h with
  | stop => exact .stop hf
  | step h _ ih => exact .step (fun e => by rw [hH _ e] at h; cases h) h (ih hf)
theorem masked_stops {machine : Machine} {ret : UInt64} {b : Option UInt8} : ∀ s, ((masked machine ret b).observe s).programCounter = ret → (masked machine ret b).step s = none := fun _ e => ite_eq_left e
end Proven.Top

namespace JT
open Proven.Top
/-- a run whose steps all start at a program counter in [lo, lo + n) -/
inductive RunsIn (M : Machine) (lo n : Nat) : M.State → M.State → Prop
  | stop {s} : RunsIn M lo n s s
  | step {s t f} : lo ≤ (M.observe s).programCounter.toNat ∧ (M.observe s).programCounter.toNat < lo + n → M.step s = some t → RunsIn M lo n t f → RunsIn M lo n s f
theorem RunsIn.runs {M : Machine} {lo n : Nat} {s f : M.State} (h : RunsIn M lo n s f) : Runs M s f := by
  induction h with
  | stop => exact .stop
  | step _ h _ ih => exact .step h ih
theorem RunsIn.one {M : Machine} {n : Nat} {s t : M.State} (hn : 0 < n) (h : M.step s = some t) : RunsIn M (M.observe s).programCounter.toNat n s t :=
  .step ⟨Nat.le_refl _, by omega⟩ h .stop
theorem RunsIn.trans {M : Machine} {lo n : Nat} {a b c : M.State} (h1 : RunsIn M lo n a b) (h2 : RunsIn M lo n b c) : RunsIn M lo n a c := by
  induction h1 with
  | stop => exact h2
  | step hp hs _ ih => exact .step hp hs (ih h2)
/-- a run that stays off `ret` until it ends there -/
theorem RunsIn.to {M : Machine} {lo n : Nat} {ret : UInt64} (hr : ¬ (lo ≤ ret.toNat ∧ ret.toNat < lo + n)) {s f : M.State} (h : RunsIn M lo n s f) (hf : (M.observe f).programCounter = ret) : RunsTo M ret s f := by
  induction h with
  | stop => exact .stop hf
  | step hp h _ ih => exact .step (fun e => hr (by rw [← e]; exact hp)) h (ih hf)
end JT
