/- What a run of a compiled program does when it cannot give its output: the statements (`StopsWith`, `EndsWith`,
`CompileOutcome`) and their proof for every general target (`C_outcome_g`), from the lift lemmas of
Nano/Main/TopOn.lean.  The frozen `CompileCorrect` (Spec/Alloc.lean) speaks only of runs that have an output, so the
stop cases are stated here, outside Spec/, as a proposal for the owner.  Reader-level theorems: Main/CleanStop.lean. -/
import Nano.Main.TopOn
import Spec.Loader
import Nano.SelfHost.Bridge.TopOk
import Nano.Main.NatStop
namespace NanoMain
open Proven.Top Proven.Top.Alloc ParSpec Templates JT

/-- the status of a run that stopped at the buffer capacity: −105, Linux's `ENOBUFS` negated (`oomFlag`, out of work memory, is −12) -/
def capStatus : UInt64 := 0xFFFFFFFFFFFFFF97
/-- the status of a run whose output is longer than the output block: −34 (`outputFlag`) -/
def roomStatus : UInt64 := 0xFFFFFFFFFFFFFFDE

/-- the status of a run that stopped at an operation on Nats whose exact result is 2^64 or more: −75, Linux's `EOVERFLOW` negated -/
def bigStatus : UInt64 := 0xFFFFFFFFFFFFFFB5

/-- **a clean stop with status `status`**: the run returns to the caller, the status register holds `status`,
the output length register holds 0, every byte outside the work block is unchanged (so the whole output block is
unchanged too), the kept registers are kept and the machine is configured. -/
def StopsWith (machine : Machine) (status : UInt64) (startState : machine.State) (call : Call)
    (finishState : machine.State) : Prop :=
  (RunsTo machine call.returnAddress startState finishState) ∧
    ((machine.observe finishState).register machine.mapping.status = status) ∧
    ((machine.observe finishState).register machine.mapping.outputLength = 0) ∧
    (∀ address, Outside address (call.workAddress, call.workLength) →
      (machine.observe finishState).memory address = (machine.observe startState).memory address) ∧
    (KeptRegisters machine startState finishState) ∧ (machine.configured finishState)

/-- **a normal end with output `out`**: what `CompileCorrect` promises: status 0, also when `out` is empty,
and the output with its length. -/
def EndsWith (machine : Machine) (startState : machine.State) (call : Call) (out : List UInt8)
    (finishState : machine.State) : Prop :=
  (RunsTo machine call.returnAddress startState finishState) ∧
    ((machine.observe finishState).register machine.mapping.status = 0) ∧
    (readMemory (machine.observe finishState) call.outputAddress out.length = some out) ∧
    ((machine.observe finishState).register machine.mapping.outputLength = out.length.toUInt64) ∧
    (∀ address, Outside address (call.outputAddress, out.length) →
      Outside address (call.workAddress, call.workLength) →
      (machine.observe finishState).memory address = (machine.observe startState).memory address) ∧
    (KeptRegisters machine startState finishState) ∧ (machine.configured finishState)

/-- **every run of a compiled program, by its reference semantics `Sem` and its work memory** (`ld`: the machine's
loader contract, `True` where there is none). For a correctly started run:
* too little work memory: a clean stop with status −12, whatever `Sem` says;
* enough work memory and the program reaches a Nat of 2^64 or more: a clean stop with status −75;
* enough work memory, no such Nat, and `Sem` stops at the capacity: a clean stop with status −105;
* enough work memory and `Sem` gives `out`: `out` has at most as many bytes as the work memory has words; if it fits the output block the run ends
  normally with `out`, else it is a clean stop with status −34. -/
def CompileOutcome (machine : Machine) (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) : Prop :=
  ∀ (src : List UInt8) (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
    ((compile (SrcC.mk src) = some compiled) ∧ (StartCorrect machine startState call compiled.code input) ∧
      (ld startState call compiled.code input)) →
    ((call.workLength < memoryNeeded compiled input) →
      ∃ finishState, StopsWith machine oomFlag startState call finishState) ∧
    ((memoryNeeded compiled input ≤ call.workLength) → ∀ p, (pOf src = some p) →
      ((BigNat p input) → ∃ finishState, StopsWith machine bigStatus startState call finishState) ∧
      ((¬ BigNat p input) → (Sem κC p input = .error .cap) → ∃ finishState, StopsWith machine capStatus startState call finishState) ∧
      (∀ out, (Sem κC p input = .ok out) → (out.length ≤ call.workLength / 8) ∧
        ((out.length ≤ call.outputLength) → ∃ finishState, EndsWith machine startState call out finishState) ∧
        ((call.outputLength < out.length) → ∃ finishState, StopsWith machine roomStatus startState call finishState)))

variable {T : GTarget}

/-- the program of a text is one of the parser's -/
theorem pOf_parsed {x : List UInt8} {p : List DefA} (h : pOf x = some p) : ∃ ts, ParsesProgram ts p := by
  unfold pOf at h
  split at h
  · rename_i hx; cases h; obtain ⟨ts, -, hp, -⟩ := Classical.choose_spec hx; exact ⟨ts, hp⟩
  · cases h

/-- where the text's program reaches a big Nat, the program that Gen gets stops for it, or for a full list -/
theorem StageOut.big {p p' : List DefA} (h : StageOut p p') {x : List UInt8} (hx : pOf x = some p) {κ : Nat} {inp : List UInt8} (hb : BigNat p inp)
    (hc : SemF κ p' inp ≠ .error .cap) : SemF κ p' inp = .error .big := by
  obtain ⟨ts, hp⟩ := pOf_parsed hx
  rcases hs : SemF κ p' inp with e | y
  · cases e with
    | cap => exact absurd hs hc
    | stuck => exact absurd hs (h.gen.not_stuck κ inp)
    | big => rfl
  · exact absurd ((h.sem κ inp y).1 hs) (hb.not_ok (genp hp).self κ y)

/-- where the text's program finds a list full and reaches no big Nat, the program that Gen gets finds one full, too -/
theorem StageOut.full {p p' : List DefA} (h : StageOut p p') {x : List UInt8} (hx : pOf x = some p) {κ : Nat} {inp : List UInt8} (hc : Sem κ p inp = .error .cap)
    (hn : ¬ BigNat p inp) : SemF κ p' inp = .error .cap := by
  obtain ⟨ts, hp⟩ := pOf_parsed hx
  rcases hs : SemF κ p' inp with e | y
  · cases e with
    | cap => rfl
    | stuck => exact absurd hs (h.gen.not_stuck κ inp)
    | big =>
      obtain ⟨sigs, G, ht⟩ := h.gen.ty
      exact absurd (big_code ht h.gen.self (genp hp).self (fun κ => by rw [← parsed_sem hp]; exact (genp hp).not_stuck κ inp) (fun κ out => h.sem κ inp out) hs) hn
  · rw [(h.sem κ inp y).1 hs] at hc; cases hc

/-- the return at a stop that the meaning has, too, when the work block holds at least `Msp` bytes -/
theorem run_stop (L : T.Laws) (xk : EStop) {gen : List UInt8 → List UInt8} (hE : GenOKG T gen) (hwin : 2 ^ 31 ≤ T.M.ramStart)
    {src : List UInt8} {p : List DefA} (hG : GenFacts (mC src) p) {s : T.M.State} {call : Call} {x : List UInt8}
    (hne : gen src ≠ []) (hlen : src.length ≤ 2 ^ 20) (sc : StartCorrect T.M s call (gen src) x)
    (hld : T.loader s call (gen src) x) (hSem : SemF κC p x = .error xk.s)
    (hmem : max 16 (Msp p x) ≤ call.workLength) :
    ∃ s', Runs T.M s s' ∧ (T.M.observe s').programCounter = call.returnAddress ∧
      (T.M.observe s').register T.M.mapping.status = UInt64.ofInt (stopImm xk.f) ∧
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
    (by omega) with ⟨y', hS', -⟩ | ⟨xk', hS', hS⟩ | ⟨-, hlt⟩
  · rw [hSem] at hS'; cases hS'
  · obtain rfl : xk' = xk := by rw [hSem] at hS'; cases xk <;> cases xk' <;> first | rfl | cases hS'
    exact host_stop L I hC sc hld (by omega) xk'.f_ne hS
  · omega

/-- an output is a list in the work memory, one word for each byte -/
theorem out_le {p : List DefA} (hP : GenP p) (hL : LinearK p) {x y : List UInt8}
    (hx : x.length ≤ 2 ^ 20) (hSem : SemF κC p x = .ok y) {wb wl : Nat} (h8 : wb % 8 = 0) (h31 : 2 ^ 31 ≤ wb)
    (h32 : wb + wl ≤ 2 ^ 32) (hmem : max 16 (Msp p x) ≤ wl) : y.length ≤ wl / 8 := by
  have hl16 := Nat.le_max_left 16 (Msp p x)
  have hlM := Nat.le_max_right 16 (Msp p x)
  have h24 : 248 ≤ Msp p x := Msp_ge (ov := fun _ => none) p x
  have e : (wb + wl) / 8 * 8 - 8 = wb + 16 + (wl / 8 * 8 - 24) := by omega
  obtain ⟨a, l, H', hs, hB, hS⟩ | hr | ⟨xk, -, hS⟩ := gen_all hP (OvOK.none hP hL) x hx [] (wb + 16) ((wb + wl) / 8 * 8 - 8)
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

/-- a full list needs more than there is between 2^31 and 2^32 -/
theorem not_full {p : List DefA} (hP : GenP p) (hL : LinearK p) {x : List UInt8} (hx : x.length ≤ 2 ^ 20) {wb wl : Nat} (h8 : wb % 8 = 0) (h31 : 2 ^ 31 ≤ wb)
    (h32 : wb + wl ≤ 2 ^ 32) (hmem : max 16 (Msp p x) ≤ wl) : SemF κC p x ≠ .error .cap := by
  intro hSem
  have hl16 := Nat.le_max_left 16 (Msp p x)
  have hlM := Nat.le_max_right 16 (Msp p x)
  have h24 : 248 ≤ Msp p x := Msp_ge (ov := fun _ => none) p x
  have e : (wb + wl) / 8 * 8 - 8 = wb + 16 + (wl / 8 * 8 - 24) := by omega
  obtain ⟨a, l, H', -, -, hS⟩ | hr | ⟨xk, hr, hS⟩ := gen_all hP (OvOK.none hP hL) x hx [] (wb + 16) ((wb + wl) / 8 * 8 - 8)
    (startH (wb + 16)) (.start (by omega) (by unfold nSizes; omega) (by omega))
  · rw [hSem] at hS; cases hS
  · have hr' : RSV (fun _ => none) p x [] (wb + 16) (wl / 8 * 8 - 24) = .error .room := by unfold RSV; rw [← e]; exact hr
    have := room_lt (by omega) (by omega) (by omega) hr'
    have hle : Msp p x ≤ wl := Nat.le_trans hlM hmem
    unfold Msp MspV at hle; omega
  · obtain rfl : xk = .cap := by rw [hSem] at hS; cases xk <;> first | rfl | cases hS
    have T := semAtF_lo (pcOf κC (wb + 16) (UInt64.ofNat x.length) (inpW x) [] (fun _ => none)) p ((wb + wl) / 8 * 8 - 8) (fun _ _ q => by cases q) (p.length - 1) []
      ((wb + wl) / 8 * 8 - 8) (startH (wb + 16)) (Nat.le_refl _) (by show wb + 16 + 8 * nSizes + 8 ≤ _; unfold nSizes; omega)
    rw [hr] at T
    have T : wb + 16 + 16 + 8 * maxRoom ≤ (wb + wl) / 8 * 8 - 8 := T rfl
    have : maxRoom = 268435456 := by decide
    omega

/-- **every run of a compiled program, on any general target that stops at the return address** (the real machines: `outcome_of_masked`) -/
theorem C_outcome_g (L : T.Laws) {ret : UInt64} (hH : ∀ s, (T.M.observe s).programCounter = ret → T.M.step s = none) (gen : List UInt8 → List UInt8) (hE : GenOKG T gen)
    (hwin : 2 ^ 31 ≤ T.M.ramStart) : CompileOutcome T.M (fun s call code x => (T.loader s call code x) ∧ (call.returnAddress = ret)) (compileGen gen) := by
  intro x compiled input s call ⟨compiles, sc, hld, hret⟩
  subst hret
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
      exact ⟨f, runsTo_of_runs hH r pc, st, ol, fr, kp, cf⟩
    · obtain rfl : p0 = p' := Option.some.inj (hpo.symm.trans hp')
      refine ⟨fun hS => ?_, fun hn hS => ?_, fun out hS => ⟨?_, fun hfit => ?_, fun hlong => ?_⟩⟩
      · obtain ⟨f, r, pc, st, ol, fr, kp, cf⟩ := run_stop L .big hE hwin hG hc.1 hc.2 sc hld (hS0.big hpo hS (by
          have c1 := (blocks_of L sc).workLo; have c2 := (blocks_of L sc).workHi; have r32 := L.ram.2
          exact not_full hG.gen hG.lin sc.inputSmall sc.workAligned (by omega) (by omega) hmem)) hmem
        exact ⟨f, runsTo_of_runs hH r pc, st.trans (by decide), ol, fr, kp, cf⟩
      · obtain ⟨f, r, pc, st, ol, fr, kp, cf⟩ := run_stop L .cap hE hwin hG hc.1 hc.2 sc hld (hS0.full hpo hS hn) hmem
        exact ⟨f, runsTo_of_runs hH r pc, st.trans (by decide), ol, fr, kp, cf⟩
      · have c1 := (blocks_of L sc).workLo; have c2 := (blocks_of L sc).workHi
        have r32 := L.ram.2
        exact out_le hG.gen hG.lin sc.inputSmall ((hS0.sem _ _ _).2 hS) sc.workAligned (by omega) (by omega) hmem
      · obtain ⟨f, r, pc, st, rd, ol, fr, kp, cf⟩ := run_ok L hE hwin hG hc.1 hc.2 sc hld ((hS0.sem _ _ _).2 hS) hfit hmem
        exact ⟨f, runsTo_of_runs hH r pc, st, rd, ol, fr, kp, cf⟩
      · obtain ⟨f, r, pc, st, ol, fr, kp, cf⟩ := run_full L hE hwin hG hc.1 hc.2 sc hld ((hS0.sem _ _ _).2 hS) hlong hmem
        exact ⟨f, runsTo_of_runs hH r pc, st.trans (by decide), ol, fr, kp, cf⟩
  · cases compiles

/-! ## the real machines, from the masked ones (Nano/Run/ReturnTo) -/
variable {M : Machine} {ld : M.State → Call → List UInt8 → List UInt8 → Prop} {compile : SrcC → Option CompiledA}
theorem stops_unmasked {b : Option UInt8} {st : UInt64} {s f : M.State} {call : Call} (hb : (M.observe s).memory call.returnAddress = b)
    (h : StopsWith (masked M call.returnAddress b) st s call f) : StopsWith M st s call f :=
  let ⟨r, a, o, m, k, c⟩ := h
  ⟨runsTo_of_masked r.runs.1 r.runs.2, a, o, fun x hx => frame_unmasked hb c.2 (m x hx), k, c.1⟩

theorem ends_unmasked {b : Option UInt8} {out : List UInt8} {s f : M.State} {call : Call} (hb : (M.observe s).memory call.returnAddress = b)
    (h : EndsWith (masked M call.returnAddress b) s call out f) : EndsWith M s call out f :=
  let ⟨r, a, o, l, m, k, c⟩ := h
  ⟨runsTo_of_masked r.runs.1 r.runs.2, a, read_unmasked (machine := M) f o, l, fun x hx hy => frame_unmasked hb c.2 (m x hx hy), k, c.1⟩

theorem outcome_of_masked {ldM : ∀ ret b, (masked M ret b).State → Call → List UInt8 → List UInt8 → Prop} (hr : M.ramEnd ≤ 2 ^ 64)
    (hl : ∀ {s call code input}, StartCorrect M s call code input → ld s call code input → ∀ b, ldM call.returnAddress b s call code input)
    (h : ∀ ret b, CompileOutcome (masked M ret b) (fun s call code x => (ldM ret b s call code x) ∧ (call.returnAddress = ret)) compile) : CompileOutcome M ld compile := by
  intro src compiled input s call ⟨h1, sc, h3⟩
  obtain ⟨a, b⟩ := h call.returnAddress _ src compiled input s call ⟨h1, sc.masked hr, hl sc h3 _, rfl⟩
  refine ⟨fun q => (a q).imp fun _ q => stops_unmasked rfl q, fun q p hp => ⟨fun e => ((b q p hp).1 e).imp fun _ q => stops_unmasked rfl q,
    fun n e => ((b q p hp).2.1 n e).imp fun _ q => stops_unmasked rfl q, fun out e => ?_⟩⟩
  obtain ⟨c1, c2, c3⟩ := (b q p hp).2.2 out e
  exact ⟨c1, fun q => (c2 q).imp fun _ q => ends_unmasked rfl q, fun q => (c3 q).imp fun _ q => stops_unmasked rfl q⟩

/-! ## too little work memory, or the output does not fit (Spec's `CompileReports`) -/
theorem sem_of_computes {x : List UInt8} {α β : Type} {f : α → β} {eI : α → List UInt8} {eO : β → List UInt8} (h : Computes (⟨x⟩ : SrcC) f eI eO) (a : α) :
    ∃ p, pOf x = some p ∧ Sem κC p (eI a) = .ok (eO (f a)) := by
  have h := h a
  change srcRun ⟨x⟩ (eI a) = _ at h
  simp only [srcRun] at h
  cases hp : pOf x with
  | none => rw [hp] at h; cases h
  | some p => rw [hp] at h; exact ⟨p, rfl, toOption_some h⟩

theorem reports_run (H : CompileOutcome M ld compile) {program : SrcC} {compiled : CompiledA} {α β : Type} {f : α → β} {eI : α → List UInt8} {eO : β → List UInt8} (a : α)
    {s : M.State} {call : Call} (h1 : compile program = some compiled) (h2 : Computes program f eI eO) (sc : StartCorrect M s call compiled.code (eI a)) (hl : ld s call compiled.code (eI a))
    (bad : (call.workLength < memoryNeeded compiled (eI a)) ∨ (call.outputLength < (eO (f a)).length)) :
    ∃ t, StopsWith M (if call.workLength < memoryNeeded compiled (eI a) then oomFlag else outputFlag) s call t := by
  obtain ⟨p, hp, hS⟩ := sem_of_computes (x := program.text) h2 a
  obtain ⟨r1, r2⟩ := H program.text compiled (eI a) s call ⟨h1, sc, hl⟩
  by_cases hm : call.workLength < memoryNeeded compiled (eI a)
  · rw [ite_eq_left hm]; exact r1 hm
  · rw [ite_eq_right hm]; exact ((r2 (Nat.le_of_not_lt hm) p hp).2.2 _ hS).2.2 (bad.resolve_left hm)

theorem reports_of_outcome (H : CompileOutcome M (fun _ _ _ _ => True) compile) : CompileReports M compile :=
  fun _ _ _ _ _ a _ _ h1 h2 sc bad => reports_run H a h1 h2 sc trivial bad
theorem reports_loaded_of_outcome {X W : M.State → Nat → Prop} (H : CompileOutcome M (fun s call code _ => LoaderMaps X W s call code) compile) : CompileReportsLoaded M X W compile :=
  fun _ _ _ _ _ a _ _ h1 h2 sc hl bad => reports_run H a h1 h2 sc hl bad

end NanoMain
