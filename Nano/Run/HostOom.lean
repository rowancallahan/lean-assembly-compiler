/- The generic host lift, part 4 (over any general target `GTarget`): the out-of-memory returns.  `stub_run`: the stub
`addi a0, x0, imm; addi a1, x0, 0; ld ra, 0(a2); ld s0, 8(a2)` as a machine run (the two `addi` by `addi_ok` between anchors, the two `ld` as one
safe J run between anchors, so a target may fuse them); `host_stop`: main stops (out of room, or at the buffer
capacity), the run reaches that stop's stub and returns with its status (−12 or −105) and output length 0, memory changed
only in the work block; `host_tiny`: the same (−12) for a work block of fewer than 240 usable bytes. -/
import Nano.Run.HostOk
namespace JT
open Proven.Top Proven.Top.Alloc SimW CallProbe ParSpec Templates

variable {T : GTarget}

/-- the stub's tail, from its second word to the `jalr`: a0 as it is, a1 := 0, ra and s0 reloaded from the work base -/
theorem stub_tail (L : T.Laws) {K : LayW} {Cj : List J} {I : Img} {s0 s : T.M.State} {b : Nat} {st : CallProbe.St}
    (hl : T.lay K Cj I) (hR : T.Rel K Cj I s0 (b + 1, st) s)
    (v1 : I.vis (b + 1)) (v2 : I.vis (b + 2)) (v4 : I.vis (b + 4))
    (c1 : Cj[b + 1]? = some (.addi 11 0 0))
    (c2 : Cj[b + 2]? = some (.ld 1 12 0)) (c3 : Cj[b + 3]? = some (.ld 8 12 8))
    (z : st.x 0 = 0) (w0 : wok K (st.x 12).toNat) (w8 : wok K ((st.x 12).toNat + 8)) :
    ∃ s' st', Runs T.M s s' ∧ T.Rel K Cj I s0 (b + 4, st') s' ∧ st'.x 1 = st.m (st.x 12).toNat ∧
      st'.x 8 = st.m ((st.x 12).toNat + 8) ∧ st'.x 11 = 0 ∧
      ∀ j, j ≠ 1 → j ≠ 8 → j ≠ 11 → st'.x j = st.x j := by
  obtain ⟨s2, r2, R2⟩ := L.addi_ok hl hR v1 v2 c1 (.inr rfl) (by omega) (by omega)
  generalize e2 : CallProbe.wr st 11 (st.x 0 + UInt64.ofInt 0) = st2 at R2
  have q12 : st2.x 12 = st.x 12 := by rw [← e2]; simp [CallProbe.wr, CallProbe.upd]
  have qm : st2.m = st.m := by rw [← e2]; simp [CallProbe.wr]
  have ea0 : CallProbe.ea (st.x 12) 0 = (st.x 12).toNat := by simp [CallProbe.ea]
  have ea8 : CallProbe.ea (st.x 12) 8 = (st.x 12).toNat + 8 := by simp [CallProbe.ea]; omega
  have hS1 : SafeX K Cj (b + 2, st2) := by
    simp only [SafeX, c2, q12, ea0]; exact ⟨by omega, by omega, by omega, by omega, by omega, w0⟩
  have hs1 : CallProbe.step Cj (b + 2, st2) = some (b + 2 + 1, CallProbe.wr st2 1 (st2.m (CallProbe.ea (st2.x 12) 0))) :=
    CallProbe.s_ld c2
  generalize e3 : CallProbe.wr st2 1 (st2.m (CallProbe.ea (st2.x 12) 0)) = st3 at hs1
  have q12' : st3.x 12 = st.x 12 := by rw [← e3]; simp [CallProbe.wr, CallProbe.upd, q12]
  have qm' : st3.m = st.m := by rw [← e3, ← qm]; simp [CallProbe.wr]
  have hS2 : SafeX K Cj (b + 2 + 1, st3) := by
    simp only [SafeX, show b + 2 + 1 = b + 3 by omega, c3, q12', ea8]
    exact ⟨by omega, by omega, by omega, by omega, by omega, w8⟩
  have hs2 : CallProbe.step Cj (b + 2 + 1, st3) =
      some (b + 2 + 1 + 1, CallProbe.wr st3 8 (st3.m (CallProbe.ea (st3.x 12) 8))) :=
    CallProbe.s_ld (by rw [show b + 2 + 1 = b + 3 by omega]; exact c3)
  obtain ⟨s4, r4, R4⟩ := gsim L hl (.head hS1 hs1 (.head hS2 hs2 (.refl _))) v2 v4 R2
  refine ⟨s4, _, Runs.trans r2 r4, R4, ?_⟩
  rw [← e3, ← e2]
  simp [CallProbe.wr, CallProbe.upd, ea0, ea8, z]
  exact ⟨rfl, fun j a b c => by simp [a, b, c]⟩

/-- the whole stub before its `jalr`: a0 := imm (wrapping) first -/
theorem stub_run (L : T.Laws) {K : LayW} {Cj : List J} {I : Img} {s0 s : T.M.State} {b : Nat} {st : CallProbe.St}
    (hl : T.lay K Cj I) (hR : T.Rel K Cj I s0 (b, st) s) {imm : Int} (hi1 : -2048 ≤ imm) (hi2 : imm < 2048)
    (v0 : I.vis b) (v1 : I.vis (b + 1)) (v2 : I.vis (b + 2)) (v4 : I.vis (b + 4))
    (c0 : Cj[b]? = some (.addi 10 0 imm)) (c1 : Cj[b + 1]? = some (.addi 11 0 0))
    (c2 : Cj[b + 2]? = some (.ld 1 12 0)) (c3 : Cj[b + 3]? = some (.ld 8 12 8))
    (z : st.x 0 = 0) (w0 : wok K (st.x 12).toNat) (w8 : wok K ((st.x 12).toNat + 8)) :
    ∃ s' st', Runs T.M s s' ∧ T.Rel K Cj I s0 (b + 4, st') s' ∧ st'.x 1 = st.m (st.x 12).toNat ∧
      st'.x 8 = st.m ((st.x 12).toNat + 8) ∧ st'.x 10 = UInt64.ofInt imm ∧ st'.x 11 = 0 ∧
      ∀ j, j ≠ 1 → j ≠ 8 → j ≠ 10 → j ≠ 11 → st'.x j = st.x j := by
  obtain ⟨s1, r1, R1⟩ := L.addi_ok hl hR v0 v1 c0 (.inl rfl) hi1 hi2
  have q : ∀ j, j ≠ 10 → (CallProbe.wr st 10 (st.x 0 + UInt64.ofInt imm)).x j = st.x j := fun j h => by simp [CallProbe.wr, CallProbe.upd, h]
  have q10 : (CallProbe.wr st 10 (st.x 0 + UInt64.ofInt imm)).x 10 = UInt64.ofInt imm := by simp [CallProbe.wr, CallProbe.upd, z]
  have qm : (CallProbe.wr st 10 (st.x 0 + UInt64.ofInt imm)).m = st.m := by simp [CallProbe.wr]
  obtain ⟨s2, st2, r2, R2, f1, f8, f11, fo⟩ := stub_tail L hl R1 v1 v2 v4 c1 c2 c3 (by rw [q 0 (by decide), z]) (by rw [q 12 (by decide)]; exact w0) (by rw [q 12 (by decide)]; exact w8)
  rw [q 12 (by decide), qm] at f1 f8
  exact ⟨s2, st2, Runs.trans r1 r2, R2, f1, f8, by rw [fo 10 (by decide) (by decide) (by decide), q10], f11, fun j a b c d => by rw [fo j a b d, q j c]⟩

theorem oomFlag_eq : UInt64.ofInt (-12) = oomFlag := by decide

/-- the status value of a stop: −105 at the buffer capacity, −75 at a Nat of 2^64 or more, −12 out of work memory -/
def stopImm : Fail → Int
  | .cap => -105
  | .big => -75
  | _ => -12

/-- **from a stop back to the caller**: `b` is the word at which `exitT imm` begins; the run comes to its first word, or, with the status `v` in a0, to its second one -/
theorem stop_gen (L : T.Laws) {I : Img} {s : T.M.State} {call : Call} {x : List UInt8} (sc : StartCorrect T.M s call I.code x)
    (hld : T.loader s call I.code x) {Cj : List J} (hv : T.valid Cj I) (hsz : 16 ≤ (call.workAddress.toNat + call.workLength) / 8 * 8 - call.workAddress.toNat)
    {b e : Nat} {v : UInt64} {imm : Int} (hi1 : -2048 ≤ imm) (hi2 : imm < 2048) (hb : At Cj b (exitT imm)) {s0 : CallProbe.St} (hs0 : jOfG T s (T.M.observe s).programCounter.toNat I.ly = s0)
    (h : ∃ s2, SStarX (callLay T s call x.length 0) Cj (0, s0) (e, s2) ∧ s2.m (s0.x 12).toNat = s0.x 1 ∧ s2.m ((s0.x 12).toNat + 8) = s0.x 8 ∧ s2.x 0 = 0 ∧
      (∀ j, keepR j = true → s2.x j = s0.x j) ∧ (e = b ∧ v = UInt64.ofInt imm ∨ e = b + 1 ∧ v = s2.x 10)) :
    ∃ s', Runs T.M s s' ∧ (T.M.observe s').programCounter = call.returnAddress ∧
      (T.M.observe s').register T.M.mapping.status = v ∧
      (T.M.observe s').register T.M.mapping.outputLength = 0 ∧
      (∀ a, Outside a (call.workAddress, call.workLength) → (T.M.observe s').memory a = (T.M.observe s).memory a) ∧
      KeptRegisters T.M s s' ∧ T.M.configured s' := by
  have wa : call.workAddress.toNat % 8 = 0 := sc.workAligned
  obtain ⟨j1, -, -, -, j12, -⟩ := jregs L sc (T.M.observe s).programCounter.toNat I.ly
  subst hs0
  obtain ⟨s2, h2, m12, m8, z2, k2, he⟩ := h
  obtain ⟨hl, hR0⟩ := enter L sc hld (callLay T s call x.length 0) rfl rfl rfl (by simp [callLay]; omega) rfl rfl rfl (Nat.zero_le _) hv
  have c := fun i (h : i < 5) => At.at hb i h
  have t0 : Cj[b]? = some (.addi 10 0 imm) := (c 0 (by omega)).trans rfl
  have t1 : Cj[b + 1]? = some (.addi 11 0 0) := (c 1 (by omega)).trans rfl
  have t2 : Cj[b + 2]? = some (.ld 1 12 0) := (c 2 (by omega)).trans rfl
  have t3 : Cj[b + 3]? = some (.ld 8 12 8) := (c 3 (by omega)).trans rfl
  have t4 : Cj[b + 4]? = some (.jalr 0 1) := (c 4 (by omega)).trans rfl
  obtain ⟨v1, v2, v3⟩ := L.vis_err Cj I b imm hv t0 t1
  have v5 : I.vis (b + 4) := L.vis_ret Cj I _ hv t4
  have k12 := k2 12 (by decide)
  have w0 : wok (callLay T s call x.length 0) (s2.x 12).toNat := by rw [k12, j12]; simp only [wok, callLay]; omega
  have w8 : wok (callLay T s call x.length 0) ((s2.x 12).toNat + 8) := by rw [k12, j12]; simp only [wok, callLay]; omega
  obtain ⟨s5, st5, r5, R5, f1, f8, f10, f11, fo⟩ : ∃ s5 st5, Runs T.M s s5 ∧ T.Rel (callLay T s call x.length 0) Cj I s (b + 4, st5) s5 ∧ st5.x 1 = s2.m (s2.x 12).toNat ∧
      st5.x 8 = s2.m ((s2.x 12).toNat + 8) ∧ st5.x 10 = v ∧ st5.x 11 = 0 ∧ ∀ j, j ≠ 1 → j ≠ 8 → j ≠ 10 → j ≠ 11 → st5.x j = s2.x j := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨s', r1, R1⟩ := gsim L hl h2 (L.entry Cj I hv).1 v1 hR0
      obtain ⟨s5, st5, r5, h⟩ := stub_run L hl R1 hi1 hi2 v1 v2 v3 v5 t0 t1 t2 t3 z2 w0 w8
      exact ⟨s5, st5, Runs.trans r1 r5, h⟩
    · obtain ⟨s', r1, R1⟩ := gsim L hl h2 (L.entry Cj I hv).1 v2 hR0
      obtain ⟨s5, st5, r5, R5, f1, f8, f11, fo⟩ := stub_tail L hl R1 v2 v3 v5 t1 t2 t3 z2 w0 w8
      exact ⟨s5, st5, Runs.trans r1 r5, R5, f1, f8, fo 10 (by decide) (by decide) (by decide), f11, fun j a b _ d => fo j a b d⟩
  have hra : (st5.x 1).toNat % T.M.returnAlignment = 0 := by rw [f1, k12, m12, j1]; exact sc.returnAligned
  obtain ⟨s6, r6, pc6, q10, q11, kept, -, frame, cfg⟩ := fin_on L hl R5 v5 (L.live_ret Cj I _ hv t4) t4 hra
    (fun j hj => by
      have : j ≠ 1 ∧ j ≠ 8 ∧ j ≠ 10 ∧ j ≠ 11 := by simp [keepR] at hj; omega
      rw [fo j this.1 this.2.1 this.2.2.1 this.2.2.2]; exact k2 j hj)
    (by rw [f8, k12]; exact m8) rfl call.workAddress.toNat (call.workAddress.toNat + call.workLength) (Nat.le_refl _) (by simp [callLay]; omega)
    [] rfl (fun i hi => absurd hi (by simp))
  refine ⟨s6, Runs.trans r5 r6, by rw [pc6, f1, k12, m12, j1], by rw [status_reg L, q10, f10],
    by rw [outLen_reg L, q11, f11], fun a hw => ?_, kept, cfg⟩
  have := frame a.toNat a.toNat_lt (by simp [callLay]; omega) hw
  rwa [UInt64.ofNat_toNat] at this

/-- **from the first word of a stop back to the caller** -/
theorem stop_on (L : T.Laws) {I : Img} {s : T.M.State} {call : Call} {x : List UInt8} (sc : StartCorrect T.M s call I.code x)
    (hld : T.loader s call I.code x) {Cj : List J} (hv : T.valid Cj I) (hsz : 16 ≤ (call.workAddress.toNat + call.workLength) / 8 * 8 - call.workAddress.toNat)
    {b : Nat} {imm : Int} (hi1 : -2048 ≤ imm) (hi2 : imm < 2048) (hb : At Cj b (exitT imm))
    (h : StopAt (callLay T s call x.length 0) Cj (jOfG T s (T.M.observe s).programCounter.toNat I.ly) b) :
    ∃ s', Runs T.M s s' ∧ (T.M.observe s').programCounter = call.returnAddress ∧
      (T.M.observe s').register T.M.mapping.status = UInt64.ofInt (imm) ∧
      (T.M.observe s').register T.M.mapping.outputLength = 0 ∧
      (∀ a, Outside a (call.workAddress, call.workLength) → (T.M.observe s').memory a = (T.M.observe s).memory a) ∧
      KeptRegisters T.M s s' ∧ T.M.configured s' := by
  obtain ⟨s2, h2, m12, m8, z2, k2, -⟩ := h
  exact stop_gen L sc hld hv hsz hi1 hi2 hb rfl ⟨s2, h2, m12, m8, z2, k2, .inl ⟨rfl, rfl⟩⟩

/-- **a stop, on any target**: if main's kinded semantics fails with `room`, `cap` or `big` in the work block, the run returns
to the caller with that stop's status and output length 0, memory changed only in the work block, the kept registers,
configured -/
theorem host_stop (L : T.Laws) {ov : Nat → Option HandRun} {p : List DefA} (I : Img) (hC : HasCode ov p fun Cj => T.valid Cj I)
    {s : T.M.State} {call : Call} {x : List UInt8} (sc : StartCorrect T.M s call I.code x)
    (hld : T.loader s call I.code x)
    (h16 : call.workAddress.toNat + 248 ≤ (call.workAddress.toNat + call.workLength) / 8 * 8)
    {fk : Fail} (hk : fk ≠ .stuck)
    (hS : ∀ Tb, semAtF (pcOf 268435456 (call.workAddress.toNat + 16) (UInt64.ofNat x.length)
      (NanoMain.inpW x) Tb ov) p (p.length - 1) [] ((call.workAddress.toNat + call.workLength) / 8 * 8 - 8)
      (startH (call.workAddress.toNat + 16)) = .error fk) :
    ∃ s', Runs T.M s s' ∧ (T.M.observe s').programCounter = call.returnAddress ∧
      (T.M.observe s').register T.M.mapping.status = UInt64.ofInt (stopImm fk) ∧
      (T.M.observe s').register T.M.mapping.outputLength = 0 ∧
      (∀ a, Outside a (call.workAddress, call.workLength) → (T.M.observe s').memory a = (T.M.observe s).memory a) ∧
      KeptRegisters T.M s s' ∧ T.M.configured s' := by
  obtain ⟨Cj, pr, S0, Tb, hv, -, hst, -, -, -, hrun⟩ := host_run L I hC sc
  obtain ⟨-, -, -, j11, j12, -⟩ := jregs L sc (T.M.observe s).programCounter.toNat I.ly
  have hr := (hrun h16 0).2 fk hk (by rw [j12, j11]; exact hS Tb)
  by_cases hb : fk = .big
  · -- a Nat of 2^64 or more: the status is in a0, and the run is at the second word of the stub for missing memory
    subst hb
    obtain ⟨s2, h2, m12, m8, ⟨z2, z10⟩, k2, -⟩ := hr
    exact stop_gen (b := 1) (imm := -12) L sc hld hv (by omega) (by decide) (by decide) (At.dt hst 1 5 (by rw [stubJ_len]; unfold stubN; omega)) rfl
      ⟨s2, h2, m12, m8, z2, k2, .inr ⟨rfl, by rw [z10 rfl]; decide⟩⟩
  refine stop_on L sc hld hv (by omega) (by cases fk <;> decide) (by cases fk <;> decide) ?_ hr.stopAt
  cases fk with
  | stuck => exact absurd rfl hk
  | big => exact absurd rfl hb
  | room => exact At.dt hst 1 5 (by rw [stubJ_len]; unfold stubN; omega)
  | cap => exact At.dt hst 6 5 (by rw [stubJ_len]; unfold stubN; omega)

/-- **an output that is longer than the output block, on any target**: the run returns to the caller with status −34 and output length 0; the output block is not touched -/
theorem host_full (L : T.Laws) {ov : Nat → Option HandRun} {p : List DefA} (I : Img) (hC : HasCode ov p fun Cj => T.valid Cj I)
    {s : T.M.State} {call : Call} {x : List UInt8} (sc : StartCorrect T.M s call I.code x)
    (hld : T.loader s call I.code x)
    (h16 : call.workAddress.toNat + 248 ≤ (call.workAddress.toNat + call.workLength) / 8 * 8)
    (y : List UInt8) (hSem : NanoMain.SemF NanoMain.κC p x = .ok y) (hy : call.outputLength < y.length)
    (hS : ∀ Tb, ∃ vs H', semAt (pcOf 268435456 (call.workAddress.toNat + 16) (UInt64.ofNat x.length)
      (NanoMain.inpW x) Tb ov) p (p.length - 1) [] ((call.workAddress.toNat + call.workLength) / 8 * 8 - 8)
      (startH (call.workAddress.toNat + 16)) = some (vs, H')) :
    ∃ s', Runs T.M s s' ∧ (T.M.observe s').programCounter = call.returnAddress ∧
      (T.M.observe s').register T.M.mapping.status = UInt64.ofInt (-34) ∧
      (T.M.observe s').register T.M.mapping.outputLength = 0 ∧
      (∀ a, Outside a (call.workAddress, call.workLength) → (T.M.observe s').memory a = (T.M.observe s).memory a) ∧
      KeptRegisters T.M s s' ∧ T.M.configured s' := by
  obtain ⟨Cj, pr, S0, Tb, hv, -, -, -, hex, -, hrun⟩ := host_run L I hC sc
  obtain ⟨-, -, -, j11, j12, -, j14, -⟩ := jregs L sc (T.M.observe s).programCounter.toNat I.ly
  obtain ⟨vs, H', hSd⟩ := hS Tb
  obtain ⟨y', hSem', -, hlong⟩ := (hrun h16 0).1 vs H' (by rw [j12, j11]; exact hSd)
  rw [hSem] at hSem'; cases hSem'
  have b2 := (blocks_of L sc).outHi; have r32 := L.ram.2
  exact stop_on L sc hld hv (by omega) (by decide) (by decide) hex (hlong (by rw [j14]; simp; omega))

/-- **tiny work block, on any target**: fewer than 248 usable bytes: the start code's own check returns to the caller
with status = −12 and output length 0, memory changed only in the work block, the kept registers, configured -/
theorem host_tiny (L : T.Laws) {ov : Nat → Option HandRun} {p : List DefA} (I : Img) (hC : HasCode ov p fun Cj => T.valid Cj I)
    {s : T.M.State} {call : Call} {x : List UInt8} (sc : StartCorrect T.M s call I.code x)
    (hld : T.loader s call I.code x)
    (hsm : (call.workAddress.toNat + call.workLength) / 8 * 8 < call.workAddress.toNat + 248) :
    ∃ s', Runs T.M s s' ∧ (T.M.observe s').programCounter = call.returnAddress ∧
      (T.M.observe s').register T.M.mapping.status = oomFlag ∧
      (T.M.observe s').register T.M.mapping.outputLength = 0 ∧
      (∀ a, Outside a (call.workAddress, call.workLength) → (T.M.observe s').memory a = (T.M.observe s).memory a) ∧
      KeptRegisters T.M s s' ∧ T.M.configured s' := by
  obtain ⟨a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, e3, f1, f2, g1, r32⟩ := blocks_of L sc
  have r0 := L.ram.1
  let base := (T.M.observe s).programCounter.toNat
  let s0 := jOfG T s base I.ly
  obtain ⟨j1, j2, j10, j11, j12, j13, j14, j0, jb⟩ := jregs L sc base I.ly
  obtain ⟨Cj, pr, S0, Tb, hv, hc18, hst, hss, -, hE0, -⟩ := host_run L I hC sc
  let wb := call.workAddress.toNat
  have wa : wb % 8 = 0 := sc.workAligned
  let E0 := (wb + call.workLength) / 8 * 8
  have x12 : (s0.x 12).toNat = wb := by rw [j12]
  change ((s0.x 2 >>> 3) <<< 3).toNat = E0 at hE0
  let KL := callLay T s call x.length 0
  obtain ⟨hl, hR0⟩ := enter L sc hld KL rfl rfl rfl (by simp [KL, callLay]; omega) rfl rfl rfl (Nat.zero_le _) hv
  have hE : E0 = (call.workAddress.toNat + call.workLength) / 8 * 8 := rfl
  have hwb : wb = call.workAddress.toNat := rfl
  have r31 : E0 ≤ 2 ^ 32 := by omega
  -- the start code's size check
  have hsw := hss
  have q0 : Cj[0]? = some (.jal 0 (S0 : Int)) := by have := hst 0 (by simp [stubJ]); simpa [stubJ] using this
  have c0 := At.at hsw 0 (by simp [startPre]); have c1 := At.at hsw 1 (by simp [startPre])
  have c2 := At.at hsw 2 (by simp [startPre]); have c3 := At.at hsw 3 (by simp [startPre])
  have c4 := At.at hsw 4 (by simp [startPre]); have c5 := At.at hsw 5 (by simp [startPre])
  have c6 := At.at hsw 6 (by simp [startPre]); have c7 := At.at hsw 7 (by simp [startPre])
  simp only [startPre, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at c0 c1 c2 c3 c4 c5 c6 c7
  have hS0 := At.len hss (by simp [startPre])
  rw [show startPre.length = 8 from rfl] at hS0
  let sc' : CallProbe.St := Templates.put (Templates.put (Templates.put (Templates.put s0 30 (UInt64.ofNat ((s0.x 12).toNat + 240))) 31 (s0.x 2 >>> (3 : Nat).toUInt64)) 31 ((s0.x 2 >>> 3) <<< 3)) 31 (UInt64.ofNat (E0 - 8))
  have scx : ∀ j, j ≠ 30 → j ≠ 31 → sc'.x j = s0.x j := by intro j h1 h2; simp [sc', h1, h2]
  have hsx : SStarX KL Cj (0, s0) (S0 + 5, sc') := by
    refine SStarX.jmp q0 S0 (by omega) ⟨by omega, hc18⟩ ?_
    refine SStarX.addi c0 ((s0.x 12).toNat + 240) (by omega) (by omega) (by decide) ?_
    refine .head (by simp [SafeX, c1]) (by simp only [CallProbe.step, c1]; rfl) ?_
    refine SStarX.slli c2 (by decide) ?_
    refine SStarX.addi c3 (E0 - 8) (by show (((s0.x 2 >>> 3) <<< 3).toNat : Int) + (-8) = _; omega) (by omega) (by decide) ?_
    refine SStarX.bgeu (off := 4) c4 (by decide) (fun q => ?_) (fun _ => ?_)
    · exfalso; simp [CallProbe.wr, CallProbe.upd, Templates.put] at q; omega
    · have e : ∀ s1 : CallProbe.St, s1 = sc' → SStarX KL Cj (S0 + 5, s1) (S0 + 5, sc') := fun _ h => h ▸ .refl _
      exact e _ (by simp [sc', CallProbe.wr, Templates.put, CallProbe.upd])
  obtain ⟨v4, v5, v6⟩ := L.vis_err Cj I (S0 + 5) (-12) hv c5 c6
  obtain ⟨s1, r1, R1⟩ := gsim L hl hsx (L.entry Cj I hv).1 v4 hR0
  obtain ⟨s2, r2, R2⟩ := L.addi_ok hl R1 v4 v5 c5 (.inl rfl) (by omega) (by omega)
  obtain ⟨s3, r3, R3⟩ := L.addi_ok hl R2 v5 v6 c6 (.inr rfl) (by omega) (by omega)
  generalize hs2 : CallProbe.wr (CallProbe.wr sc' 10 (sc'.x 0 + UInt64.ofInt (-12))) 11
    ((CallProbe.wr sc' 10 (sc'.x 0 + UInt64.ofInt (-12))).x 0 + UInt64.ofInt 0) = st2 at R3
  have x2 : ∀ j, j ≠ 10 → j ≠ 11 → j ≠ 30 → j ≠ 31 → st2.x j = s0.x j := by
    intro j a b c d; rw [← hs2]; simp [CallProbe.wr, CallProbe.upd, a, b]; exact scx j c d
  have z00 : sc'.x 0 = 0 := by rw [scx 0 (by decide) (by decide), j0]
  have x210 : st2.x 10 = UInt64.ofInt (-12) := by rw [← hs2]; simp [CallProbe.wr, CallProbe.upd, z00]
  have x211 : st2.x 11 = 0 := by rw [← hs2]; simp [CallProbe.wr, CallProbe.upd, z00]; decide
  have r21 : st2.x 1 = s0.x 1 := x2 1 (by decide) (by decide) (by decide) (by decide)
  have hra : (st2.x 1).toNat % T.M.returnAlignment = 0 := by rw [r21, j1]; exact sc.returnAligned
  obtain ⟨s4, r4, pc4, q10, q11, kept, -, frame, cfg⟩ := fin_on L hl R3 (pr := S0 + 5 + 1 + 1) v6 (L.live_ret Cj I _ hv c7)
    (by rw [show S0 + 5 + 1 + 1 = S0 + 7 by omega]; exact c7) hra
    (fun j hj => by
      have : j ≠ 10 ∧ j ≠ 11 ∧ j ≠ 30 ∧ j ≠ 31 := by simp [keepR] at hj; omega
      exact x2 j this.1 this.2.1 this.2.2.1 this.2.2.2)
    (x2 8 (by decide) (by decide) (by decide) (by decide)) rfl wb (wb + call.workLength) (Nat.le_refl _)
    (by simp [KL, callLay]; omega) [] rfl (fun i hi => absurd hi (by simp))
  have hst' := status_reg L
  refine ⟨s4, Runs.trans r1 (Runs.trans r2 (Runs.trans r3 r4)), by rw [pc4, r21, j1],
    by rw [hst', q10, x210]; exact oomFlag_eq, by rw [outLen_reg L, q11, x211], fun a hw => ?_, kept, cfg⟩
  have := frame a.toNat a.toNat_lt (by simp [KL, callLay]; omega) hw
  rwa [UInt64.ofNat_toNat] at this

end JT
