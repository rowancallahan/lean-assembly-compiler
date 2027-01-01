-- SPDX-License-Identifier: GPL-2.0-only
import End_change
import Sem86
import NanoParts
/-! # The machine code of `change`, on Kraken's model of x86-64
Every end is named, for every input of up to 2^20 bytes: nothing is assumed about how long the lists get. For code/change.sh. -/
namespace Files
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc X86K ParSpec
/-- the text files/nano/change.lean -/
noncomputable abbrev text : List UInt8 := NanoUser.nano.src
/-- what the code gives for an input: an output, or nothing if it is longer than 2^20 or a list on the way gets over nano's limit of 2^21 -/
noncomputable def coded (x : List UInt8) : Option (List UInt8) := if 2 ^ 20 < x.length then none else match pOf text with
  | none => none
  | some p => match Sem κC p x with | .ok l => some l | .error _ => none
theorem coded_part : Follows coded Change.m := by
  intro x l h; unfold coded at h; split at h
  · cases h
  · rename_i hx; split at h
    · cases h
    · rename_i p hp; split at h
      · rename_i l' hS; cases h; rw [← NanoUser.m.same]
        obtain ⟨p', ds, st, dm, hp', hemit, hnd, hn, hm, hmn, hmp, hmr⟩ := emitXs_slice NanoUser.nano.reads
        cases hp.symm.trans hp'
        rcases ev_sem (κ := κC) hp hemit hnd hn hm hmn hmp hmr (by omega) (by decide) (NanoUser.nano.computes x) with q | q <;> rw [hS] at q <;> cases q
        rfl
      · cases h
theorem parsed {src : List UInt8} {comp : CompiledA} (h : compileNanoX86 (SrcC.mk src) = some comp) : ∃ p, pOf src = some p := by
  unfold compileNanoX86 compileGen at h; split at h
  · rename_i hc
    obtain ⟨p, _, _, hp⟩ := src_prog (genOKG_x86 (M := x86K) (X := X86Executable) (W := X86Writable) src hc.1).1 hc.2
    exact ⟨p, hp⟩
  · cases h
/-- **every run of the code**, started as nano's theorem wants it, with 33555255 bytes of work memory and 2^21 bytes for the output: it comes back, and either `Change.m input` stands in the output, has at most 2^21 bytes, and the status is 0 or 1, or the status is -2 (a list got over nano's limit; the number is that of the nano used here, cdec48c6d, `capStatus`; later ones may have another), and outside of the work memory nothing has changed -/
theorem code_ends (code : CompiledA) (compiled : compileNanoX86 (SrcC.mk text) = some code) (input : List UInt8) (start : x86K.State) (call : Call) (started : StartCorrect x86K start call code.code input)
    (mapped : LoaderMaps X86Executable X86Writable start call code.code) (memory : 33555255 ≤ call.workLength) (room : 2 ^ 21 ≤ call.outputLength) :
    (∃ finish, coded input = some (Change.m input) ∧ (Change.m input).length ≤ 2 ^ 21 ∧ EndsWith x86K start call (Change.m input) finish) ∨ (∃ finish, coded input = none ∧ StopsWith x86K capStatus start call finish) := by
  have small : ¬ 2 ^ 20 < input.length := Nat.not_lt.2 started.inputSmall
  have O := C_outcome_release_x86K text code input start call ⟨compiled, started, mapped⟩
  obtain ⟨p, hp⟩ := parsed compiled
  obtain ⟨O1, O2⟩ := O.2 (by rw [Space.gen_space compiled]; exact Nat.le_trans (NanoUser.nano.work_memory input) (Nat.le_trans (by decide) memory)) p hp
  rcases hs : Sem κC p input with e | l
  · cases e with
    | cap => obtain ⟨s1, e⟩ := O1 hs; exact .inr ⟨s1, by unfold coded; rw [if_neg small, hp]; simp only [hs], e⟩
    | stuck => exact absurd hs (sem_not_stuck hp κC _)
  · have c : coded input = some l := by unfold coded; rw [if_neg small, hp]; simp only [hs]
    have e := coded_part input l c; subst e
    obtain ⟨len, O3⟩ := O2 _ hs; obtain ⟨s1, e⟩ := O3 (Nat.le_trans len room)
    exact .inl ⟨s1, c, len, e⟩
/-- **nano's code changes files as Lean's library says**: carried out record by record, the first round that writes anything writes exactly the orders of `change`, and then comes the end. If the code gives up in some round, no order was carried out.
`strikes'` stands for files/process/rounds.lean, which is not proved here -/
theorem code_strikes {n : Nat} {D : Disk} {op : Op} (hD : Full D) (sent : Sent n op) (nr6 : op.code ≠ 6) {k : Nat} {os : List Order} {e : After} (hr : strikes' coded D op.data k (begin' n op) = some (os, e)) :
    e = .over 0 ∧ change n D op = .ok os := part_strikes coded_part hD sent nr6 hr
end Files
