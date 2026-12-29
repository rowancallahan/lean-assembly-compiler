/- The generic host lift, part 4 (over any general target `GTarget`): the out-of-memory returns.  `stub_run`: the stub
`addi a0, x0, imm; addi a1, x0, 0; ld ra, 0(a2); ld s0, 8(a2)` as a machine run (the two `addi` by `addi_ok` between anchors, the two `ld` as one
safe J run between anchors, so a target may fuse them); `host_stop`: main stops (out of room, or at the buffer
capacity), the run reaches that stop's stub and returns with its status (−1 or −2) and output length 0, memory changed
only in the work block; `host_tiny`: the same (−1) for a work block of fewer than 24 usable bytes. -/
import Nano.Run.HostOk
namespace JT
open Proven.Top Proven.Top.Alloc SimW CallProbe ParSpec Templates

variable {T : GTarget}

/-- the stub tail before its `jalr`: a0 := imm (wrapping), a1 := 0, ra and s0 reloaded from the work base -/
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
  obtain ⟨s2, r2, R2⟩ := L.addi_ok hl R1 v1 v2 c1 (.inr rfl) (by omega) (by omega)
  generalize e2 : CallProbe.wr (CallProbe.wr st 10 (st.x 0 + UInt64.ofInt imm)) 11
    ((CallProbe.wr st 10 (st.x 0 + UInt64.ofInt imm)).x 0 + UInt64.ofInt 0) = st2 at R2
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
  refine ⟨s4, _, Runs.trans r1 (Runs.trans r2 r4), R4, ?_⟩
  rw [← e3, ← e2]
  simp [CallProbe.wr, CallProbe.upd, ea0, ea8, z]
  exact ⟨rfl, fun j a b c d => by simp [a, b, c, d]⟩

theorem oomFlag_eq : UInt64.ofInt (-1) = oomFlag := by decide

/-- the status value of a stop: −2 at the buffer capacity, −1 out of work memory -/
def stopImm : Fail → Int
  | .cap => -2
  | _ => -1

/-- **a stop, on any target**: if main's kinded semantics fails with `room` or `cap` in the work block, the run returns
to the caller with that stop's status and output length 0, memory changed only in the work block, the kept registers,
configured -/
theorem host_stop (L : T.Laws) (c : List UInt8) {ts : List UInt64} {p : List DefA} (hP : ParsesProgram ts p)
    (Ks : List (List Nat)) (hO : OwnSpec.progOk [] [] Ks p = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hXl : (serialize p).length < 2 ^ 31) (h : C.g41 c (serialize p) ≠ []) (hdb : ∀ d ∈ p, DB d)
    (I : Img) (hB : ∀ Cj : List J, Cj.length < 2 ^ 18 →
      C.g41 c (serialize p) = C.g40 16777216 c (Cj.map encG) 0 [] →
      (∀ j ∈ Cj, SimW.JOK j) → T.valid Cj I)
    {s : T.M.State} {call : Call} {x : List UInt8} (sc : StartCorrect T.M s call I.code x)
    (hld : T.loader s call I.code x)
    (h16 : call.workAddress.toNat + 24 ≤ (call.workAddress.toNat + call.workLength) / 8 * 8)
    {fk : Fail} (hk : fk ≠ .stuck)
    (hS : ∀ Tb, semAtF (pcOf 2097152 (call.workAddress.toNat + 16) (UInt64.ofNat x.length)
      (NanoMain.inpW x) Tb) p (p.length - 1) [] ((call.workAddress.toNat + call.workLength) / 8 * 8)
      (startH (call.workAddress.toNat + 16)) = .error fk) :
    ∃ s', Runs T.M s s' ∧ (T.M.observe s').programCounter = call.returnAddress ∧
      (T.M.observe s').register T.M.mapping.status = UInt64.ofInt (stopImm fk) ∧
      (T.M.observe s').register T.M.mapping.outputLength = 0 ∧
      (∀ a, Outside a (call.workAddress, call.workLength) → (T.M.observe s').memory a = (T.M.observe s).memory a) ∧
      KeptRegisters T.M s s' ∧ T.M.configured s' := by
  obtain ⟨a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, e3, f1, f2, g1, r32⟩ := blocks_of L sc
  have r0 := L.ram.1
  have ilen := sc.inputLength
  have xs := sc.inputSmall
  let base := (T.M.observe s).programCounter.toNat
  let s0 := jOfG T s base I.ly
  obtain ⟨j1, j2, j10, j11, j12, j13, j0, jb⟩ := jregs L sc base I.ly
  have hx11 : s0.x 11 = UInt64.ofNat x.length := j11
  have hxm : ∀ i, i < x.length → lbm s0.m ((s0.x 10).toNat + i) = (x.getD i 0).toUInt64 := by
    intro i hi
    obtain ⟨-, hr⟩ := read_some sc.inputLoaded
    show lbm (wordM T.M s) _ = _
    rw [lbm_wordM, j10]; unfold gbM; rw [hr i hi, List.getElem?_eq_getElem hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  obtain ⟨Cj, pr, S0, Tb, hg, hc18, hst, -, -, hwd, hrun⟩ :=
    gen_mainN c hP Ks hO hK2 hXl h hdb s0 x hx11 (by omega) hxm
  have hv := hB Cj hc18 hg hwd
  let wb := call.workAddress.toNat
  let E0 := (wb + call.workLength) / 8 * 8
  have x12 : (s0.x 12).toNat = wb := by rw [j12]
  have x10 : (s0.x 10).toNat = call.inputAddress.toNat := by rw [j10]
  have x11' : (s0.x 11).toNat = x.length := by rw [j11]; simp; omega
  have hE0 : ((s0.x 2 >>> 3) <<< 3).toNat = E0 := by
    rw [j2]
    have : (call.workAddress + call.workLength.toUInt64).toNat = wb + call.workLength := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.toUInt64]
      rw [Nat.mod_eq_of_lt (show call.workLength < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, this]
    simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, E0]; omega
  let KL : LayW := ⟨base, wb, E0, call.inputAddress.toNat, x.length, call.outputAddress.toNat,
    0, T.m0 s⟩
  have hb4 : 4 * Cj.length ≤ 2 ^ 20 := by omega
  obtain ⟨s2, h2, m12, m8, z2, k2, -⟩ := (hrun KL E0 hE0 j0 (by rw [x12]; exact sc.workAligned) (by rw [x12]; omega)
    (by rw [x12]; omega) (by omega) (fun n off h => by
      have hn := (List.getElem?_eq_some_iff.1 h).1
      have := L.off_le Cj I n off hv h
      have e : s0.lo (n + 1) = I.off (n + 1) := rfl
      rw [jb, e]; omega) (by rw [x10, x11']; omega)
    (by rw [x10, x11', x12]; omega) (by rw [x12]; exact Nat.le_refl _) (Nat.le_refl _) jb
    (fun i hi => by rw [x11'] at hi; rw [x10]; exact Or.inr (Or.inl ⟨by simp [KL], by simp [KL]; omega⟩))).2
    fk hk (by rw [x12, hx11]; exact hS Tb)
  obtain ⟨hl, hR0⟩ := enter L sc hld KL rfl rfl rfl (by simp [KL, E0]; omega) rfl rfl rfl (Nat.zero_le _) hv
  have cs : ∀ i, i < 11 → Cj[i]? = (stubJ S0)[i]? := fun i hi => by
    have := hst i (by rw [stubJ_len]; unfold stubN; omega); rwa [Nat.zero_add] at this
  obtain ⟨t0, t1, t2, t3, t4⟩ : Cj[stubW fk]? = some (.addi 10 0 (stopImm fk)) ∧
      Cj[stubW fk + 1]? = some (.addi 11 0 0) ∧ Cj[stubW fk + 2]? = some (.ld 1 12 0) ∧
      Cj[stubW fk + 3]? = some (.ld 8 12 8) ∧ Cj[stubW fk + 4]? = some (.jalr 0 1) := by
    cases fk with
    | stuck => exact absurd rfl hk
    | room => exact ⟨cs 1 (by omega), cs 2 (by omega), cs 3 (by omega), cs 4 (by omega), cs 5 (by omega)⟩
    | cap => exact ⟨cs 6 (by omega), cs 7 (by omega), cs 8 (by omega), cs 9 (by omega), cs 10 (by omega)⟩
  have hi : -2048 ≤ stopImm fk ∧ stopImm fk < 2048 := by cases fk <;> decide
  obtain ⟨v1, v2, v3⟩ := L.vis_err Cj I (stubW fk) (stopImm fk) hv t0 t1
  have v5 : I.vis (stubW fk + 4) := L.vis_ret Cj I _ hv t4
  obtain ⟨s', r1, R1⟩ := gsim L hl h2 (L.entry Cj I hv).1 v1 hR0
  have k12 : s2.x 12 = s0.x 12 := k2 12 (by decide)
  have wa : wb % 8 = 0 := sc.workAligned
  obtain ⟨s5, st5, r5, R5, f1, f8, f10, f11, fo⟩ := stub_run L hl R1 hi.1 hi.2 v1 v2 v3 v5 t0 t1 t2 t3 z2
    (by rw [k12, x12]; simp only [wok, KL, E0]; omega) (by rw [k12, x12]; simp only [wok, KL, E0]; omega)
  have hra : (st5.x 1).toNat % 4 = 0 := by rw [f1, k12, m12, j1]; exact sc.returnAligned
  obtain ⟨s6, r6, pc6, q10, q11, kept, -, frame, cfg⟩ := fin_on L hl R5 v5 (L.live_ret Cj I _ hv t4) t4 hra
    (fun j hj => by
      have : j ≠ 1 ∧ j ≠ 8 ∧ j ≠ 10 ∧ j ≠ 11 := by simp [keepR] at hj; omega
      rw [fo j this.1 this.2.1 this.2.2.1 this.2.2.2]; exact k2 j hj)
    (by rw [f8, k12]; exact m8) rfl wb (wb + call.workLength) (Nat.le_refl _) (by simp [KL, E0]; omega)
    [] rfl (fun i hi => absurd hi (by simp))
  have hst' := status_reg L
  refine ⟨s6, Runs.trans r1 (Runs.trans r5 r6), by rw [pc6, f1, k12, m12, j1], by rw [hst', q10, f10],
    by rw [outLen_reg L, q11, f11], fun a hw => ?_, kept, cfg⟩
  have := frame a.toNat a.toNat_lt (by simp [KL]; omega) hw
  rwa [UInt64.ofNat_toNat] at this

/-- **tiny work block, on any target**: fewer than 24 usable bytes: the start code's own check returns to the caller
with status = −1 and output length 0, memory changed only in the work block, the kept registers, configured -/
theorem host_tiny (L : T.Laws) (c : List UInt8) {ts : List UInt64} {p : List DefA} (hP : ParsesProgram ts p)
    (Ks : List (List Nat)) (hO : OwnSpec.progOk [] [] Ks p = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hXl : (serialize p).length < 2 ^ 31) (h : C.g41 c (serialize p) ≠ []) (hdb : ∀ d ∈ p, DB d)
    (I : Img) (hB : ∀ Cj : List J, Cj.length < 2 ^ 18 →
      C.g41 c (serialize p) = C.g40 16777216 c (Cj.map encG) 0 [] →
      (∀ j ∈ Cj, SimW.JOK j) → T.valid Cj I)
    {s : T.M.State} {call : Call} {x : List UInt8} (sc : StartCorrect T.M s call I.code x)
    (hld : T.loader s call I.code x)
    (hsm : (call.workAddress.toNat + call.workLength) / 8 * 8 < call.workAddress.toNat + 24) :
    ∃ s', Runs T.M s s' ∧ (T.M.observe s').programCounter = call.returnAddress ∧
      (T.M.observe s').register T.M.mapping.status = oomFlag ∧
      (T.M.observe s').register T.M.mapping.outputLength = 0 ∧
      (∀ a, Outside a (call.workAddress, call.workLength) → (T.M.observe s').memory a = (T.M.observe s).memory a) ∧
      KeptRegisters T.M s s' ∧ T.M.configured s' := by
  obtain ⟨a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, e3, f1, f2, g1, r32⟩ := blocks_of L sc
  have r0 := L.ram.1
  have ilen := sc.inputLength
  have xs := sc.inputSmall
  let base := (T.M.observe s).programCounter.toNat
  let s0 := jOfG T s base I.ly
  obtain ⟨j1, j2, j10, j11, j12, j13, j0, jb⟩ := jregs L sc base I.ly
  have hx11 : s0.x 11 = UInt64.ofNat x.length := j11
  have hxm : ∀ i, i < x.length → lbm s0.m ((s0.x 10).toNat + i) = (x.getD i 0).toUInt64 := by
    intro i hi
    obtain ⟨-, hr⟩ := read_some sc.inputLoaded
    show lbm (wordM T.M s) _ = _
    rw [lbm_wordM, j10]; unfold gbM; rw [hr i hi, List.getElem?_eq_getElem hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  obtain ⟨Cj, pr, S0, Tb, hg, hc18, hst, hss, h32, hwd, -⟩ :=
    gen_mainN c hP Ks hO hK2 hXl h hdb s0 x hx11 (by omega) hxm
  have hv := hB Cj hc18 hg hwd
  let wb := call.workAddress.toNat
  have wa : wb % 8 = 0 := sc.workAligned
  let E0 := (wb + call.workLength) / 8 * 8
  have x12 : (s0.x 12).toNat = wb := by rw [j12]
  have hE0 : ((s0.x 2 >>> 3) <<< 3).toNat = E0 := by
    rw [j2]
    have : (call.workAddress + call.workLength.toUInt64).toNat = wb + call.workLength := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.toUInt64]
      rw [Nat.mod_eq_of_lt (show call.workLength < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, this]
    simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, E0]; omega
  let KL : LayW := ⟨base, wb, E0, call.inputAddress.toNat, x.length, call.outputAddress.toNat,
    0, T.m0 s⟩
  obtain ⟨hl, hR0⟩ := enter L sc hld KL rfl rfl rfl (by simp [KL, E0]; omega) rfl rfl rfl (Nat.zero_le _) hv
  -- the start code's size check
  have hsw := hss
  have q0 : Cj[0]? = some (.jal 0 (S0 : Int)) := by have := hst 0 (by simp [stubJ]); simpa [stubJ] using this
  have c0 := At.at hsw 0 (by simp [startPre]); have c1 := At.at hsw 1 (by simp [startPre])
  have c2 := At.at hsw 2 (by simp [startPre]); have c3 := At.at hsw 3 (by simp [startPre])
  have c4 := At.at hsw 4 (by simp [startPre]); have c5 := At.at hsw 5 (by simp [startPre])
  have c6 := At.at hsw 6 (by simp [startPre])
  simp only [startPre, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at c0 c1 c2 c3 c4 c5 c6
  have l12 : (s0.x 12).toNat + 24 < 2 ^ 64 := by rw [x12]; omega
  have e12 : CallProbe.ea (s0.x 12) 24 = (s0.x 12).toNat + 24 := by simp [CallProbe.ea]; omega
  let sa : CallProbe.St := CallProbe.wr s0 30 (UInt64.ofNat ((s0.x 12).toNat + 24))
  let sb : CallProbe.St := CallProbe.wr sa 31 (sa.x 2 >>> (3 : Nat).toUInt64)
  let sc' : CallProbe.St := CallProbe.wr sb 31 (sb.x 31 <<< (3 : Nat).toUInt64)
  have scx : ∀ j, j ≠ 30 → j ≠ 31 → sc'.x j = s0.x j := by
    intro j h1 h2; simp [sc', sb, sa, CallProbe.wr, CallProbe.upd, h1, h2]
  have sc30 : (sc'.x 30).toNat = wb + 24 := by
    simp [sc', sb, sa, CallProbe.wr, CallProbe.upd]; rw [x12]; omega
  have sc31 : (sc'.x 31).toNat = E0 := by
    rw [← hE0]; simp [sc', sb, sa, CallProbe.wr, CallProbe.upd]
  have hrun : CallProbe.run Cj 5 (0, s0) = some (S0 + 4, sc') := by
    have : ¬ (sc'.x 30).toNat ≤ (sc'.x 31).toNat := by rw [sc30, sc31]; omega
    simp [CallProbe.run, CallProbe.step, q0, c0, c1, c2, c3, e12, sa, sb, sc', CallProbe.wr, CallProbe.upd] at this ⊢
    exact fun hh => absurd hh (Nat.not_le.mpr this)
  have hsx : SStarX KL Cj (0, s0) (S0 + 4, sc') := SafeRun.sstar_of_run hrun (fun j hj c hc => by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · simp [CallProbe.run] at hc; subst hc; simp [SafeX, q0]; omega
    all_goals simp [CallProbe.run, CallProbe.step, q0, c0, c1, c2, e12, CallProbe.wr, CallProbe.upd] at hc
    all_goals subst hc
    all_goals simp [SafeX, c0, c1, c2, c3]
    all_goals omega)
  obtain ⟨v4, v5, v6⟩ := L.vis_err Cj I (S0 + 4) (-1) hv c4 c5
  obtain ⟨s1, r1, R1⟩ := gsim L hl hsx (L.entry Cj I hv).1 v4 hR0
  obtain ⟨s2, r2, R2⟩ := L.addi_ok hl R1 v4 v5 c4 (.inl rfl) (by omega) (by omega)
  obtain ⟨s3, r3, R3⟩ := L.addi_ok hl R2 v5 v6 c5 (.inr rfl) (by omega) (by omega)
  generalize hs2 : CallProbe.wr (CallProbe.wr sc' 10 (sc'.x 0 + UInt64.ofInt (-1))) 11
    ((CallProbe.wr sc' 10 (sc'.x 0 + UInt64.ofInt (-1))).x 0 + UInt64.ofInt 0) = st2 at R3
  have x2 : ∀ j, j ≠ 10 → j ≠ 11 → j ≠ 30 → j ≠ 31 → st2.x j = s0.x j := by
    intro j a b c d; rw [← hs2]; simp [CallProbe.wr, CallProbe.upd, a, b]; exact scx j c d
  have z00 : sc'.x 0 = 0 := by rw [scx 0 (by decide) (by decide), j0]
  have x210 : st2.x 10 = UInt64.ofInt (-1) := by rw [← hs2]; simp [CallProbe.wr, CallProbe.upd, z00]
  have x211 : st2.x 11 = 0 := by rw [← hs2]; simp [CallProbe.wr, CallProbe.upd, z00]; decide
  have r21 : st2.x 1 = s0.x 1 := x2 1 (by decide) (by decide) (by decide) (by decide)
  have hra : (st2.x 1).toNat % 4 = 0 := by rw [r21, j1]; exact sc.returnAligned
  obtain ⟨s4, r4, pc4, q10, q11, kept, -, frame, cfg⟩ := fin_on L hl R3 (pr := S0 + 4 + 1 + 1) v6 (L.live_ret Cj I _ hv c6)
    (by rw [show S0 + 4 + 1 + 1 = S0 + 6 by omega]; exact c6) hra
    (fun j hj => by
      have : j ≠ 10 ∧ j ≠ 11 ∧ j ≠ 30 ∧ j ≠ 31 := by simp [keepR] at hj; omega
      exact x2 j this.1 this.2.1 this.2.2.1 this.2.2.2)
    (x2 8 (by decide) (by decide) (by decide) (by decide)) rfl wb (wb + call.workLength) (Nat.le_refl _)
    (by simp [KL, E0]; omega) [] rfl (fun i hi => absurd hi (by simp))
  have hst' := status_reg L
  refine ⟨s4, Runs.trans r1 (Runs.trans r2 (Runs.trans r3 r4)), by rw [pc4, r21, j1],
    by rw [hst', q10, x210]; exact oomFlag_eq, by rw [outLen_reg L, q11, x211], fun a hw => ?_, kept, cfg⟩
  have := frame a.toNat a.toNat_lt (by simp [KL]; omega) hw
  rwa [UInt64.ofNat_toNat] at this

end JT
