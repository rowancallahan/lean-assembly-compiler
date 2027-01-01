/- Generic step facts for `x86K` (Testing/x86/Spec/X86/Kraken.lean, the PROPOSED Spec file): fetching the bytes of one
instruction from the code map, unfolding one step to Kraken's `Instr.interp`, and `Runs` composition. -/
import Spec.X86.Kraken
import Spec.Loader

namespace X86K
open Proven.Top
open Kraken (Labels)
open Kraken.X64 hiding MachineState

/-- the code map holds `bs` from `b` on -/
def CodeAt (s : X86KState) (b : UInt64) (bs : List UInt8) : Prop :=
  ∀ (i : Nat) (h : i < bs.length), s.code (b + i.toUInt64) = some bs[i]

/-- the fetched bytes after the first `n` -/
def fetchRest (code : UInt64 → Option UInt8) (pc : UInt64) (n : Nat) : List UInt8 :=
  ((List.map (fun i => code (pc + i.toUInt64)) (List.range' n (16 - n))).takeWhile Option.isSome).filterMap id

theorem fetch_app {code : UInt64 → Option UInt8} {pc : UInt64} {bs : List UInt8} (hl : bs.length ≤ 16)
    (h : ∀ (i : Nat) (hi : i < bs.length), code (pc + i.toUInt64) = some bs[i]) :
    x86Fetch code pc = bs ++ fetchRest code pc bs.length := by
  unfold x86Fetch
  have hr : List.range 16 = List.range bs.length ++ List.range' bs.length (16 - bs.length) := by
    rw [List.range_eq_range', List.range_eq_range']
    have := @List.range'_append_1 0 bs.length (16 - bs.length)
    rw [show bs.length + (16 - bs.length) = 16 by omega] at this
    simpa using this.symm
  have hm : (List.range bs.length).map (fun i => code (pc + i.toUInt64)) = bs.map some := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact h i (by simpa using h1)
  rw [hr, List.map_append, hm]
  unfold fetchRest
  rw [List.takeWhile_append_of_pos (by simp), List.filterMap_append]
  simp

/-- `Runs` composes -/
theorem runs_trans {M : Machine} {a b c : M.State} (h1 : Runs M a b) (h2 : Runs M b c) : Runs M a c := by
  induction h1 with
  | stop => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem step_then {s s' : X86KState} {Q : X86KState → Prop} (h : x86K.step s = some s')
    (k : ∃ t, Runs x86K s' t ∧ Q t) : ∃ t, Runs x86K s t ∧ Q t := by
  obtain ⟨t, h1, h2⟩ := k
  exact ⟨t, .step h h1, h2⟩

theorem pc_add {x P : Int64} {a : Nat} (h : x = P + Int64.ofNat a) (b c : Nat) (hc : a + b = c) :
    x + Int64.ofNat b = P + Int64.ofNat c := by
  subst h hc; rw [Int64.add_assoc]; congr 1; simp [Int64.ofNat_add]

theorem runs_one {M : Machine} {a b : M.State} (h : M.step a = some b) : Runs M a b := .step h .stop

/-- one step, unfolded to the decoded instruction -/
theorem step_of {s : X86KState} {d : X86Dec}
    (h : x86Decode s.core.pc (x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec)) = some d) :
    x86K.step s = (x86Resolve s.oracle (letI : Labels := ⟨fun _ => some d.target⟩
      d.instr.interp s.core.data ⟨s.core.pc, s.core.pc + Int64.ofNat d.length⟩
        (fun m => .done ⟨m, s.core.pc + Int64.ofNat d.length⟩) (fun a m => .done ⟨m, a⟩)) s.tick).map
      fun r => { s with core := r.1, tick := r.2 } := by
  show x86KStep s = _
  unfold x86KStep
  dsimp only
  rw [h]
  rfl

end X86K
