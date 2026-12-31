/- What a run of a compiled program does when it cannot give its output: the statements (`StopsWith`, `EndsWith`,
`CompileOutcome`) and their proof for every general target (`C_outcome_g`), from the lift lemmas of
Nano/Main/TopOn.lean.  The frozen `CompileCorrect` (Spec/Alloc.lean) speaks only of runs that have an output, so the
stop cases are stated here, outside Spec/, as a proposal for the owner.  Reader-level theorems: Main/CleanStop.lean. -/
import Nano.Main.TopOn
import Nano.SelfHost.Bridge.TopOk
namespace NanoMain
open Proven.Top Proven.Top.Alloc ParSpec Templates JT

/-- the status of a run that stopped at the buffer capacity: −2 (`oomFlag`, out of work memory, is −1) -/
def capStatus : UInt64 := 0xFFFFFFFFFFFFFFFE
/-- the status of a run whose output is longer than the output block: −3 -/
def roomStatus : UInt64 := 0xFFFFFFFFFFFFFFFD

/-- **a clean stop with status `status`**: the run returns to the caller and halts, the status register holds `status`,
the output length register holds 0, every byte outside the work block is unchanged (so the whole output block is
unchanged too), the kept registers are kept and the machine is configured. -/
def StopsWith (machine : Machine) (status : UInt64) (startState : machine.State) (call : Call)
    (finishState : machine.State) : Prop :=
  (Runs machine startState finishState) ∧
    ((machine.observe finishState).programCounter = call.returnAddress) ∧
    ((machine.observe finishState).register machine.mapping.status = status) ∧
    ((machine.observe finishState).register machine.mapping.outputLength = 0) ∧
    (∀ address, Outside address (call.workAddress, call.workLength) →
      (machine.observe finishState).memory address = (machine.observe startState).memory address) ∧
    (KeptRegisters machine startState finishState) ∧ (machine.configured finishState) ∧ (Halted machine finishState)

/-- **a normal end with output `out`**: what `CompileCorrect` promises, with the exact status: 1 when `out` is empty,
else 0. -/
def EndsWith (machine : Machine) (startState : machine.State) (call : Call) (out : List UInt8)
    (finishState : machine.State) : Prop :=
  (Runs machine startState finishState) ∧
    ((machine.observe finishState).programCounter = call.returnAddress) ∧
    ((machine.observe finishState).register machine.mapping.status = (if out = [] then 1 else 0)) ∧
    (readMemory (machine.observe finishState) call.outputAddress out.length = some out) ∧
    ((machine.observe finishState).register machine.mapping.outputLength = out.length.toUInt64) ∧
    (∀ address, Outside address (call.outputAddress, out.length) →
      Outside address (call.workAddress, call.workLength) →
      (machine.observe finishState).memory address = (machine.observe startState).memory address) ∧
    (KeptRegisters machine startState finishState) ∧ (machine.configured finishState) ∧ (Halted machine finishState)

/-- **every run of a compiled program, by its reference semantics `Sem` and its work memory** (`ld`: the machine's
loader contract, `True` where there is none). For a correctly started run:
* too little work memory: a clean stop with status −1, whatever `Sem` says;
* enough work memory and `Sem` stops at the capacity: a clean stop with status −2;
* enough work memory and `Sem` gives `out`: `out` has at most as many bytes as the work memory has words; if it fits the output block the run ends
  normally with `out`, else it is a clean stop with status −3. -/
def CompileOutcome (machine : Machine) (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) : Prop :=
  ∀ (src : List UInt8) (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
    ((compile (SrcC.mk src) = some compiled) ∧ (StartCorrect machine startState call compiled.code input) ∧
      (ld startState call compiled.code input)) →
    ((call.workLength < memoryNeeded compiled input) →
      ∃ finishState, StopsWith machine oomFlag startState call finishState) ∧
    ((memoryNeeded compiled input ≤ call.workLength) → ∀ p, (pOf src = some p) →
      ((Sem κC p input = .error .cap) → ∃ finishState, StopsWith machine capStatus startState call finishState) ∧
      (∀ out, (Sem κC p input = .ok out) → (out.length ≤ call.workLength / 8) ∧
        ((out.length ≤ call.outputLength) → ∃ finishState, EndsWith machine startState call out finishState) ∧
        ((call.outputLength < out.length) → ∃ finishState, StopsWith machine roomStatus startState call finishState)))

variable {T : GTarget}

/-- the capacity return when the work block holds at least `Msp` bytes -/
theorem run_cap (L : T.Laws) {gen : List UInt8 → List UInt8} (hE : GenOKG T gen) (hwin : 2 ^ 31 ≤ T.M.ramStart)
    {src : List UInt8} {p : List DefA} (hG : GenFacts (mC src) p) {s : T.M.State} {call : Call} {x : List UInt8}
    (hne : gen src ≠ []) (hlen : src.length ≤ 2 ^ 20) (sc : StartCorrect T.M s call (gen src) x)
    (hld : T.loader s call (gen src) x) (hSem : SemF κC p x = .error .cap)
    (hmem : max 16 (Msp p x) ≤ call.workLength) :
    ∃ s', Runs T.M s s' ∧ (T.M.observe s').programCounter = call.returnAddress ∧
      (T.M.observe s').register T.M.mapping.status = capStatus ∧
      (T.M.observe s').register T.M.mapping.outputLength = 0 ∧
      (∀ a, Outside a (call.workAddress, call.workLength) → (T.M.observe s').memory a = (T.M.observe s).memory a) ∧
      KeptRegisters T.M s s' ∧ T.M.configured s' := by
  obtain ⟨I, hI, hC⟩ := hG.code hE hne hlen
  rw [← hI] at sc hld
  have c1 := (blocks_of L sc).workLo; have c2 := (blocks_of L sc).workHi
  have r32 := L.ram.2
  have wa := sc.workAligned
  change max 16 (MspV (fun _ => none) p x) ≤ _ at hmem
  have hl16 := Nat.le_max_left 16 (MspV (fun _ => none) p x)
  have hlM := Nat.le_max_right 16 (MspV (fun _ => none) p x)
  have h24 := Msp_ge (ov := fun _ => none) p x
  rcases gen_HDM hG.gen (OvOK.none hG.gen hG.lin) x sc.inputSmall call.workAddress.toNat call.workLength wa (by omega) (by omega)
    (by omega) with ⟨y', hS', -⟩ | ⟨-, hS⟩ | ⟨-, hlt⟩
  · rw [hSem] at hS'; cases hS'
  · obtain ⟨s', r, pc, st, rest⟩ := host_stop L I hC sc hld (by omega) (fk := .cap) (by decide) hS
    exact ⟨s', r, pc, st.trans (by decide), rest⟩
  · omega

/-- an output is a list in the work memory, one word for each byte -/
theorem out_le {p : List DefA} (hP : GenP p) (hL : LinearK p) {x y : List UInt8}
    (hx : x.length ≤ 2 ^ 20) (hSem : SemF κC p x = .ok y) {wb wl : Nat} (h8 : wb % 8 = 0) (h31 : 2 ^ 31 ≤ wb)
    (h32 : wb + wl ≤ 2 ^ 32) (hmem : max 16 (Msp p x) ≤ wl) : y.length ≤ wl / 8 := by
  have hl16 := Nat.le_max_left 16 (Msp p x)
  have hlM := Nat.le_max_right 16 (Msp p x)
  have h24 : 248 ≤ Msp p x := Msp_ge (ov := fun _ => none) p x
  have e : (wb + wl) / 8 * 8 - 8 = wb + 16 + (wl / 8 * 8 - 24) := by omega
  obtain ⟨a, l, H', hs, hB, hS⟩ | hr | ⟨-, hS⟩ := gen_all hP (OvOK.none hP hL) x hx [] (wb + 16) ((wb + wl) / 8 * 8 - 8)
    (startH (wb + 16)) (.start (by omega) (by unfold nSizes; omega) (by omega))
  · rw [hSem] at hS; cases hS
    have T := semAtF_lo (pcOf κC (wb + 16) (UInt64.ofNat x.length) (inpW x) [] (fun _ => none)) p ((wb + wl) / 8 * 8 - 8) (fun _ _ q => by cases q) (p.length - 1) []
      ((wb + wl) / 8 * 8 - 8) (startH (wb + 16)) (Nat.le_refl _) (by show wb + 16 + 8 * nSizes + 8 ≤ _; unfold nSizes; omega)
    rw [hs] at T
    have T : H'.top ≤ (wb + wl) / 8 * 8 - 8 := T
    obtain ⟨b1, -, b3, -, b5, -⟩ := hB.at.2
    rw [List.length_map]; omega
  · have hr' : RSV (fun _ => none) p x [] (wb + 16) (wl / 8 * 8 - 24) = .error .room := by unfold RSV; rw [← e]; exact hr
    have := room_lt (by omega) (by omega) (by omega) hr'
    have hle : Msp p x ≤ wl := Nat.le_trans hlM hmem
    unfold Msp MspV at hle; exfalso; omega
  · rw [hSem] at hS; cases hS

/-- **every run of a compiled program, on any general target** -/
theorem C_outcome_g (L : T.Laws) (hH : HaltsAbsent T.M) (gen : List UInt8 → List UInt8) (hE : GenOKG T gen)
    (hwin : 2 ^ 31 ≤ T.M.ramStart) : CompileOutcome T.M T.loader (compileGen gen) := by
  intro x compiled input s call ⟨compiles, sc, hld⟩
  unfold compileGen at compiles
  split at compiles
  · rename_i hc
    cases Option.some.inj compiles
    obtain ⟨p0, p, hG, hsp, hpo, hS0⟩ := src_prog (hE x hc.1).1 hc.2
    have hMN : memoryNeeded ⟨gen x, 1, fun inp => [.alloc (spaceC x inp)]⟩ input = max 16 (Msp p input) := by
      simp [memoryNeeded, peak, inUse, hsp]
    rw [hMN]
    refine ⟨fun hlt => ?_, fun hmem p' hp' => ?_⟩
    · obtain ⟨f, r, pc, st, ol, fr, kp, cf⟩ := run_room L hE hwin hG hc.1 hc.2 sc hld hlt
      exact ⟨f, r, pc, st, ol, fr, kp, cf, halted_of hH sc (Nat.zero_le _) pc (fun a _ hw => fr a hw) cf⟩
    · obtain rfl : p0 = p' := Option.some.inj (hpo.symm.trans hp')
      refine ⟨fun hS => ?_, fun out hS => ⟨?_, fun hfit => ?_, fun hlong => ?_⟩⟩
      · obtain ⟨f, r, pc, st, ol, fr, kp, cf⟩ := run_cap L hE hwin hG hc.1 hc.2 sc hld (hS0.cap hS) hmem
        exact ⟨f, r, pc, st, ol, fr, kp, cf, halted_of hH sc (Nat.zero_le _) pc (fun a _ hw => fr a hw) cf⟩
      · have c1 := (blocks_of L sc).workLo; have c2 := (blocks_of L sc).workHi
        have r32 := L.ram.2
        exact out_le hG.gen hG.lin sc.inputSmall ((hS0.sem _ _ _).2 hS) sc.workAligned (by omega) (by omega) hmem
      · obtain ⟨f, r, pc, st, rd, ol, fr, kp, cf⟩ := run_ok L hE hwin hG hc.1 hc.2 sc hld ((hS0.sem _ _ _).2 hS) hfit hmem
        exact ⟨f, r, pc, st, rd, ol, fr, kp, cf, halted_of hH sc hfit pc fr cf⟩
      · obtain ⟨f, r, pc, st, ol, fr, kp, cf⟩ := run_full L hE hwin hG hc.1 hc.2 sc hld ((hS0.sem _ _ _).2 hS) hlong hmem
        exact ⟨f, r, pc, st.trans (by decide), ol, fr, kp, cf, halted_of hH sc (Nat.zero_le _) pc (fun a _ hw => fr a hw) cf⟩
  · cases compiles

end NanoMain
