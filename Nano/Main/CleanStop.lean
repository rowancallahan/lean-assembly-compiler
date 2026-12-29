/- What a run of a compiled program does when it cannot give its output: the statements (`StopsWith`, `EndsWith`,
`CompileOutcome`) and their proof for every general target (`C_outcome_g`), from the lift lemmas of
Nano/Main/TopOn.lean.  The frozen `CompileCorrect` (Spec/Alloc.lean) speaks only of runs that have an output, so the
stop cases are stated here, outside Spec/, as a proposal for the owner.  Reader-level theorems: Main/CleanStop.lean. -/
import Nano.Main.TopOn
namespace NanoMain
open Proven.Top Proven.Top.Alloc ParSpec Templates JT

/-- the status of a run that stopped at the buffer capacity: −2 (`oomFlag`, out of work memory, is −1) -/
def capStatus : UInt64 := 0xFFFFFFFFFFFFFFFE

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
* enough work memory and `Sem` gives `out`: `out` has at most 2^21 bytes, and if it fits the output block the run ends
  normally with `out`. -/
def CompileOutcome (machine : Machine) (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) : Prop :=
  ∀ (src : List UInt8) (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
    ((compile (SrcC.mk src) = some compiled) ∧ (StartCorrect machine startState call compiled.code input) ∧
      (ld startState call compiled.code input)) →
    ((call.workLength < memoryNeeded compiled input) →
      ∃ finishState, StopsWith machine oomFlag startState call finishState) ∧
    ((memoryNeeded compiled input ≤ call.workLength) → ∀ p, (pOf src = some p) →
      ((Sem κC p input = .error .cap) → ∃ finishState, StopsWith machine capStatus startState call finishState) ∧
      (∀ out, (Sem κC p input = .ok out) → (out.length ≤ 2 ^ 21) ∧
        ((out.length ≤ call.outputLength) → ∃ finishState, EndsWith machine startState call out finishState)))

/-- the parsed program of an accepted source text, its codegen facts and its work bound (`src_facts` without a meaning) -/
theorem src_prog {x : List UInt8} (hne : mC x ≠ []) (hx : x.length ≤ 2 ^ 20) :
    ∃ p, GenFacts (mC x) p ∧ spaceC x = (fun inp => max 16 (Msp p inp)) ∧ pOf x = some p := by
  obtain ⟨ts, p, hL, hP, hN, -, hQ⟩ := compiler_correctG bndStage
    (fun ts p hp hts => Templates.parsed_DB hp hts (capStage ts p hp hts)) GenFacts
    (fun c ts p hp hts hl h => ⟨c, ts, rfl, hp, hts, hl, h⟩) x hx hne
  have hpo := pOf_eq hL hP hN
  exact ⟨p, hQ, by unfold spaceC; rw [hpo], hpo⟩

variable {T : GTarget}

/-- the capacity return when the work block holds at least `Msp` bytes -/
theorem run_cap (L : T.Laws) {gen : List UInt8 → List UInt8} (hE : GenOKG T gen) (hwin : 2 ^ 31 ≤ T.M.ramStart)
    {src : List UInt8} {p : List DefA} (hG : GenFacts (mC src) p) {s : T.M.State} {call : Call} {x : List UInt8}
    (hne : gen src ≠ []) (hlen : src.length ≤ 2 ^ 20) (sc : StartCorrect T.M s call (gen src) x)
    (hld : T.loader s call (gen src) x) (hSem : Sem κC p x = .error .cap)
    (hmem : max 16 (Msp p x) ≤ call.workLength) :
    ∃ s', Runs T.M s s' ∧ (T.M.observe s').programCounter = call.returnAddress ∧
      (T.M.observe s').register T.M.mapping.status = capStatus ∧
      (T.M.observe s').register T.M.mapping.outputLength = 0 ∧
      (∀ a, Outside a (call.workAddress, call.workLength) → (T.M.observe s').memory a = (T.M.observe s).memory a) ∧
      KeptRegisters T.M s s' ∧ T.M.configured s' := by
  obtain ⟨c, ts, hB, hP, hts, hL, h⟩ := hG
  rw [← parsed_sem hP] at hSem
  obtain ⟨Ks, hO, hK2⟩ := hL
  obtain ⟨I, hI, hV⟩ := (hE src hne).2 (src_ast_len (hE src hne).1 hlen)
  rw [← hI] at sc hld
  have c1 := (blocks_of L sc).workLo; have c2 := (blocks_of L sc).workHi
  have r32 := L.ram.2
  have wa := sc.workAligned
  have hl16 := Nat.le_max_left 16 (Msp p x)
  have hlM := Nat.le_max_right 16 (Msp p x)
  have h24 := Msp_ge p x
  rcases gen_HDM (genp hP) ⟨Ks, hO, hK2⟩ x sc.inputSmall call.workAddress.toNat call.workLength wa (by omega) (by omega)
    (by omega) with ⟨y', hS', -⟩ | ⟨-, hS⟩ | ⟨-, hlt⟩
  · rw [hSem] at hS'; cases hS'
  · obtain ⟨s', r, pc, st, rest⟩ := host_stop L c (genp hP) Ks hO hK2 (ParSerLen.ser_lt hP hts) h
      (dbStage capStage c ts p hP hts ⟨Ks, hO, hK2⟩ h) I
      (fun Cj hc hg hw => hV c Cj hc hw (hB.trans hg)) sc hld (by omega) (fk := .cap) (by decide) hS
    exact ⟨s', r, pc, st.trans (by decide), rest⟩
  · omega

/-- an output is a buffer, so it has at most 2^21 bytes (for a run with enough work memory) -/
theorem out_le {ts : List UInt64} {p : List DefA} (hP : ParsesProgram ts p) (hL : LinearK p) {x y : List UInt8}
    (hx : x.length ≤ 2 ^ 20) (hSem : Sem κC p x = .ok y) {wb wl : Nat} (h8 : wb % 8 = 0) (h31 : 2 ^ 31 ≤ wb)
    (h32 : wb + wl ≤ 2 ^ 32) (hmem : max 16 (Msp p x) ≤ wl) : y.length ≤ 2 ^ 21 := by
  rw [← parsed_sem hP] at hSem
  have hl16 := Nat.le_max_left 16 (Msp p x)
  have hlM := Nat.le_max_right 16 (Msp p x)
  have e : (wb + wl) / 8 * 8 = wb + 16 + (wl / 8 * 8 - 16) := by omega
  obtain ⟨a, l, H', -, hB, hS⟩ | hr | ⟨-, hS⟩ := gen_all (genp hP) hL x hx [] (wb + 16) ((wb + wl) / 8 * 8)
    (startH (wb + 16)) (.start (by omega) (by omega) (by decide) (by omega))
  · rw [hSem] at hS; cases hS
    have hl : l.length ≤ κC := hB.2.2.2.2.1
    rw [List.length_map]; exact hl
  · have hr' : RS p x [] (wb + 16) (wl / 8 * 8 - 16) = .error .room := by unfold RS; rw [← e]; exact hr
    have := room_lt (by omega) (by omega) (by omega) hr'
    have hle : Msp p x ≤ wl := Nat.le_trans hlM hmem
    unfold Msp at hle; exfalso; omega
  · rw [hSem] at hS; cases hS

/-- **every run of a compiled program, on any general target** -/
theorem C_outcome_g (L : T.Laws) (hH : HaltsAbsent T.M) (gen : List UInt8 → List UInt8) (hE : GenOKG T gen)
    (hwin : 2 ^ 31 ≤ T.M.ramStart) : CompileOutcome T.M T.loader (compileGen gen) := by
  intro x compiled input s call ⟨compiles, sc, hld⟩
  unfold compileGen at compiles
  split at compiles
  · rename_i hc
    cases Option.some.inj compiles
    obtain ⟨p, hG, hsp, hpo⟩ := src_prog (hE x hc.1).1 hc.2
    have hMN : memoryNeeded ⟨gen x, 1, fun inp => [.alloc (spaceC x inp)]⟩ input = max 16 (Msp p input) := by
      simp [memoryNeeded, peak, inUse, hsp]
    rw [hMN]
    refine ⟨fun hlt => ?_, fun hmem p' hp' => ?_⟩
    · obtain ⟨f, r, pc, st, ol, fr, kp, cf⟩ := run_room L hE hwin hG hc.1 hc.2 sc hld hlt
      exact ⟨f, r, pc, st, ol, fr, kp, cf, halted_of hH sc (Nat.zero_le _) pc (fun a _ hw => fr a hw) cf⟩
    · obtain rfl : p = p' := Option.some.inj (hpo.symm.trans hp')
      refine ⟨fun hS => ?_, fun out hS => ⟨?_, fun hfit => ?_⟩⟩
      · obtain ⟨f, r, pc, st, ol, fr, kp, cf⟩ := run_cap L hE hwin hG hc.1 hc.2 sc hld hS hmem
        exact ⟨f, r, pc, st, ol, fr, kp, cf, halted_of hH sc (Nat.zero_le _) pc (fun a _ hw => fr a hw) cf⟩
      · obtain ⟨-, ts, -, hP, -, hL, -⟩ := hG
        have c1 := (blocks_of L sc).workLo; have c2 := (blocks_of L sc).workHi
        have r32 := L.ram.2
        exact out_le hP hL sc.inputSmall hS sc.workAligned (by omega) (by omega) hmem
      · obtain ⟨f, r, pc, st, rd, ol, fr, kp, cf⟩ := run_ok L hE hwin hG hc.1 hc.2 sc hld hS hfit hmem
        exact ⟨f, r, pc, st, rd, ol, fr, kp, cf, halted_of hH sc hfit pc fr cf⟩
  · cases compiles

end NanoMain
