/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- nano's target on the kernel's machine, and its laws. With these, nano's compiler proof runs on
the kernel's state. The dispatch `kSteps` is `rvSteps` of Nano/Run/RvTarget.lean with `k_at`. -/
import Link.Timed
import Link.Access

set_option maxRecDepth 100000

namespace Link
open LeanRV64D LeanRV64D.Functions Sail Restricted Proven.Top JT
open Proven (xval getX Retires CfgFor)
open SimW
open CallProbe (J)

noncomputable def kTarget : JTarget where
  M := kMachine
  blockLen := 1
  enc j := [BitVec.ofNat 32 (encJX j)]
  reg := id
  scratch := []
  lay K C := (rvLay K C).Ok ∧ ∀ j ∈ C, word j ∈ decWords
  m0 (q : Q) a := if a = q.ra then none else q.s.mem[a]?
  inv K C (q : Q) := (∀ a, 2 ^ 64 ≤ a → q.s.mem[a]? = K.m0 a) ∧ q.s.mem[q.ra]? = q.v ∧
    K.m0 q.ra = none ∧ ¬ wok K (q.ra - q.ra % 8) ∧ ¬ outB K q.ra ∧ ¬ io K q.ra ∧
    (q.ra + 4 ≤ K.base ∨ K.base + 4 * C.length ≤ q.ra) ∧ q.lo = K.base ∧
    q.hi = K.base + 4 * C.length ∧ q.ra < 2 ^ 64
  valid C := ∀ j ∈ C, word j ∈ decWords
  loader (q : Q) call code _ := q.lo = (riscvObserve q.s).programCounter.toNat ∧
    q.hi = q.lo + code.length ∧ q.ra = call.returnAddress.toNat ∧ q.s.mem[q.ra]? = q.v

/-- nano's layout with the byte of our code at the return address put back -/
def back (K : SimW.LayW) (q : Q) : SimW.LayW := { K with m0 := fun a => if a = q.ra then q.v else K.m0 a }

theorem lay_back {K : SimW.LayW} {C : List J} {q : Q} (h : (rvLay K C).Ok) : (rvLay (back K q) C).Ok :=
  ⟨h.b4, h.blo, h.bhi, h.wlo, h.whi, h.cw, h.ibl, h.ibh, h.obl, h.obh, h.oc⟩

theorem shown (q : Q) {a : Nat} (ha : a < 2 ^ 64) (ne : a ≠ q.ra) :
    (kTarget.M.observe q).memory (UInt64.ofNat a) = (riscv.observe (low q.s)).memory (UInt64.ofNat a) := by
  show (if (UInt64.ofNat a).toNat = q.ra then none else (q.s.mem[(UInt64.ofNat a).toNat]?).map _) = _
  have e : (UInt64.ofNat a).toNat = a := by simp [Nat.mod_eq_of_lt ha]
  rw [e, if_neg ne, rmemR _ ha]
  rfl

theorem obs_reg_low (q : Q) (r : Nat) :
    (kTarget.M.observe q).register r = (riscv.observe (low q.s)).register r := by
  show (riscvObserve q.s).register r = (riscvObserve (low q.s)).register r
  have e : riscvRegister (low q.s) r = riscvRegister q.s r := by
    unfold riscvRegister low
    split <;> first | rfl | exact get_put _ _ _ _ (by decide)
  simp only [riscvObserve, e]

theorem obs_pc_low (q : Q) :
    (kTarget.M.observe q).programCounter = (riscv.observe (low q.s)).programCounter := by
  show (riscvObserve q.s).programCounter = (riscvObserve (low q.s)).programCounter
  simp only [riscvObserve, low_pc]

theorem not_ra {K : SimW.LayW} {q : Q} (hw : ¬ wok K (q.ra - q.ra % 8)) {a k : Nat} (h : wok K a)
    (hk : k < 8) : a + k ≠ q.ra := fun e => by
  have : a % 8 = 0 := h.2.2
  exact hw (by rw [show q.ra - q.ra % 8 = a by omega]; exact h)

theorem relW_k {K : SimW.LayW} {C : List J} {s0 q : Q} {p : Nat × CallProbe.St} (hl : kTarget.lay K C)
    (h : kTarget.Rel K C s0 p q) : RelW (rvLay (back K q) C) p (low q.s) MisaOk := by
  have hK : (rvLay K C).Ok := hl.1
  obtain ⟨high_, byte, none_, nw, no, ni, apart, -, -, small⟩ := h.inv
  have hb : K.base + 4 * C.length ≤ 0x100000000 := by simpa using hK.bhi
  have hwh : K.hi ≤ 0x100000000 := hK.whi
  have hih : K.ib + K.il ≤ 0x100000000 := hK.ibh
  have hoh : K.ob + K.ol ≤ 0x100000000 := hK.obh
  refine JT.relW_of (Mi := MisaOk) (K := back K q) (C := C) (s0 := low s0.s) (p := p) (t := low q.s) (lay_back hK) ?_
  refine ⟨⟨⟨?_, ?_, ?_⟩, h.x0, ?_⟩, cfg_low h.cfg, ?_, ?_, h.bb, h.ww, ?_, ?_⟩
  · intro a ha k hk
    have ha' : wok K a := ha
    have lt : a + k < 2 ^ 64 := by unfold wok at ha'; omega
    exact (shown q lt (not_ra nw ha' hk)).symm.trans (h.w a ha' k hk)
  · intro a ha
    have ha' : io K a := ha
    have lt : a < 2 ^ 64 := by unfold io outB at ha'; omega
    exact (shown q lt (fun e => ni (e ▸ ha'))).symm.trans (h.bw a ha')
  · intro a lt h1 h2
    show (riscv.observe (low q.s)).memory (UInt64.ofNat a) =
      (if a = q.ra then q.v else K.m0 a).map UInt8.ofBitVec
    by_cases e : a = q.ra
    · rw [if_pos e, rmemR _ lt, e]
      show (q.s.mem[q.ra]?).map _ = _
      rw [byte]
    · rw [if_neg e, ← shown q lt e]; exact h.fr a lt h1 h2
  · intro r hr _
    have : r = 0 ∨ 32 ≤ r := Classical.byContradiction fun hc => hr r (by omega) (by omega) rfl
    show (riscvObserve (low q.s)).register r = (riscvObserve (low s0.s)).register r
    rw [reg_none _ this, reg_none _ this]
  · exact (obs_pc_low q).symm.trans h.pc
  · intro i hi k hk b hb'
    have hk0 : k = 0 := by simp [JT.rvFor, rvTarget] at hk; omega
    have lt : kTarget.addr K.base i + 4 * k + b < 2 ^ 64 := by
      simp only [JTarget.addr, kTarget]; omega
    have ne : kTarget.addr K.base i + 4 * k + b ≠ q.ra := by
      simp only [JTarget.addr, kTarget]; omega
    exact (shown q lt ne).symm.trans (h.code i hi k hk b hb')
  · intro j hj h32
    exact (obs_reg_low q j).symm.trans (h.x j hj h32)
  · intro a ha
    show q.s.mem[a]? = (if a = q.ra then q.v else K.m0 a)
    rw [if_neg (by omega)]
    exact high_ a ha

theorem rel_k {K : SimW.LayW} {C : List J} {s0 q : Q} {p : Nat × CallProbe.St} (hl : kTarget.lay K C)
    (conf : Conf q.s) (side : ¬ wok K (q.ra - q.ra % 8) ∧ ¬ outB K q.ra ∧ ¬ io K q.ra ∧
      K.m0 q.ra = none ∧ (q.ra + 4 ≤ K.base ∨ K.base + 4 * C.length ≤ q.ra) ∧ q.lo = K.base ∧
      q.hi = K.base + 4 * C.length ∧ q.ra < 2 ^ 64)
    (h : RelW (rvLay (back K q) C) p (low q.s) MisaOk) : kTarget.Rel K C s0 p q := by
  have hK : (rvLay K C).Ok := hl.1
  obtain ⟨nw, no, ni, none_, apart, lo_, hi_, small⟩ := side
  have hb : K.base + 4 * C.length ≤ 0x100000000 := by simpa using hK.bhi
  have hwh : K.hi ≤ 0x100000000 := hK.whi
  have hih : K.ib + K.il ≤ 0x100000000 := hK.ibh
  have hoh : K.ob + K.ol ≤ 0x100000000 := hK.obh
  have r := JT.rel_of (Mi := MisaOk) (K := back K q) (C := C) (s0 := low s0.s) (p := p) (t := low q.s) (lay_back hK) h
  have byte : q.s.mem[q.ra]? = q.v := by
    have := h.fr q.ra nw no
    exact this.trans (if_pos rfl)
  refine ⟨⟨⟨?_, ?_, ?_⟩, r.x0, ?_⟩, conf, ?_, ?_, r.bb, r.ww, ?_, ?_⟩
  · intro a ha k hk
    have lt : a + k < 2 ^ 64 := by unfold wok at ha; omega
    exact (shown q lt (not_ra nw ha hk)).trans (r.w a ha k hk)
  · intro a ha
    have lt : a < 2 ^ 64 := by unfold io outB at ha; omega
    exact (shown q lt (fun e => ni (e ▸ ha))).trans (r.bw a ha)
  · intro a lt h1 h2
    by_cases e : a = q.ra
    · show (if (UInt64.ofNat a).toNat = q.ra then none else _) = _
      have ea : (UInt64.ofNat a).toNat = a := by simp [Nat.mod_eq_of_lt lt]
      rw [ea, if_pos e, e, none_]; rfl
    · have := r.fr a lt h1 h2
      refine (shown q lt e).trans (this.trans ?_)
      show (if a = q.ra then q.v else K.m0 a).map _ = _
      rw [if_neg e]
  · intro r' hr _
    have : r' = 0 ∨ 32 ≤ r' := Classical.byContradiction fun hc => hr r' (by omega) (by omega) rfl
    show (riscvObserve q.s).register r' = (riscvObserve s0.s).register r'
    rw [reg_none _ this, reg_none _ this]
  · exact (obs_pc_low q).trans r.pc
  · intro i hi k hk b hb'
    have hk0 : k = 0 := by simp [kTarget] at hk; omega
    have lt : kTarget.addr K.base i + 4 * k + b < 2 ^ 64 := by
      simp only [JTarget.addr, kTarget]; omega
    have ne : kTarget.addr K.base i + 4 * k + b ≠ q.ra := by
      simp only [JTarget.addr, kTarget]; omega
    exact (shown q lt ne).trans (r.code i hi k hk b hb')
  · intro j hj h32
    exact (obs_reg_low q j).trans (r.x j hj h32)
  · refine ⟨fun a ha => ?_, byte, none_, nw, no, ni, apart, lo_, hi_, small⟩
    have := r.inv a ha
    exact this.trans (if_neg (by omega))

/-- one instruction: nano's simulation on the low state, our step on the kernel's -/
theorem kstep {K : SimW.LayW} {C : List J} {s0 q : Q} {pc : Nat} {st : CallProbe.St} {b : Nat × CallProbe.St}
    {j : J} (hl : kTarget.lay K C) (hR : kTarget.Rel K C s0 (pc, st) q) (hj : C[pc]? = some j)
    (acc : Acc q.s (word j))
    (sim : ∃ u0, Retires (low q.s) u0 ∧ RelW (rvLay (back K q) C) b u0 MisaOk) :
    ∃ q', Runs kTarget.M q q' ∧ kTarget.Rel K C s0 b q' ∧ q'.ra = q.ra := by
  have hK : (rvLay K C).Ok := hl.1
  have rel := relW_k hl hR
  have hpc : pc < C.length := (List.getElem?_eq_some_iff.1 hj).1
  have eC : C[pc] = j := (List.getElem?_eq_some_iff.1 hj).2
  have mem_ : word j ∈ decWords := hl.2 j (eC ▸ List.getElem_mem hpc)
  have hb : K.base + 4 * C.length ≤ 0x100000000 := by simpa using hK.bhi
  have b4 : K.base % 4 = 0 := hK.b4
  have blo : 0x80000000 ≤ K.base := hK.blo
  have at_ : (BitVec.ofNat 64 (K.base + 4 * pc)).toNat = K.base + 4 * pc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have here : q.s.regs.get? .PC = some (BitVec.ofNat 64 (K.base + 4 * pc)) := (low_pc q.s).symm.trans rel.pc
  have hw : pc < (rvLay (back K q) C).W.length := by simpa using hpc
  have bytes : Proven.instrAt q.s (BitVec.ofNat 64 (K.base + 4 * pc)) (word j) := by
    have := rel.code pc hw
    have e : (rvLay (back K q) C).W[pc] = encJX j := by simp [eC]
    rw [e] at this
    exact this
  obtain ⟨t, u, npc, rd, v, mem, did_, nx⟩ := pick q.s (word j) _ hR.cfg mem_ here (by rw [at_]; omega)
    (by rw [at_]; omega) (by rw [at_]; omega) bytes acc
  obtain ⟨u0, ret, rel0⟩ := sim
  have rel' := glue ret rel0 nx did_
  obtain ⟨high_, byte, none_, nw, no, ni, apart, lo_, hi_, small⟩ := hR.inv
  let q' : Q := { q with s := t }
  have R : kTarget.Rel K C s0 b q' :=
    rel_k (q := q') hl did_.conf ⟨nw, no, ni, none_, apart, lo_, hi_, small⟩ rel'
  have goes : Goes q t := by
    obtain ⟨high', byte', -⟩ := R.inv
    refine ⟨⟨_, here, ?_, ?_⟩, hR.cfg.mach.priv, did_.step, did_.keeps,
      byte'.trans byte.symm, fun a ha => (high' a ha).trans (high_ a ha).symm,
      moves_of q.s t (word j) _ hR.cfg mem_ here (by rw [at_]; omega) (by rw [at_]; omega)
        (by rw [at_]; omega) bytes acc did_.step,
      known_of q.s (word j) _ hR.cfg mem_ here (by rw [at_]; omega) (by rw [at_]; omega)
        (by rw [at_]; omega) bytes acc⟩
    · rw [at_, lo_]; omega
    · rw [at_, hi_]; omega
  exact ⟨q', .step (qStep_of goes) .stop, R, rfl⟩

/-- as `rv_at` of nano, for the kernel's machine -/
theorem k_at {j : J}
    (h : ∀ {K : LayRv} {C : List J} {pc : Nat} {s : CallProbe.St} {t : Proven.St} {b : Nat × CallProbe.St},
      K.Ok → RelW K (pc, s) t MisaOk → K.W[pc]? = some (encJX j) → C.length = K.W.length → SafeX K C (pc, s) →
      C[pc]? = some j → CallProbe.step C (pc, s) = some b → ∃ t', Retires t t' ∧ RelW K b t' MisaOk) :
    kTarget.StepAt j := by
  intro K C s0 pc st q b hl hR hc hS hs
  have rel := relW_k hl hR
  have hK : (rvLay (back K q) C).Ok := lay_back hl.1
  have acc := acc_of hK rel (C := C) (j := j) hS hc
  obtain ⟨t', hr, hR'⟩ := h (K := rvLay (back K q) C) hK rel (by simp [hc]) (by simp) hS hc hs
  obtain ⟨q', run, rl, -⟩ := kstep hl hR hc acc ⟨t', hr, hR'⟩
  exact ⟨q', run, rl⟩

theorem kSteps : kTarget.StepLaws where
  addi rd rs imm := k_at fun hK hR hw hl hS hc hs => by
    jcase; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS; exact sim_addi hK hR hw h1 h2 h3 h4 h5 h6
  ld rd rs off := k_at fun hK hR hw hl hS hc hs => by
    jcase; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS; exact sim_ld hK hR hw h1 h2 h3 h4 h5 h6
  sd rs2 rs1 off := k_at fun hK hR hw hl hS hc hs => by
    jcase; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS; exact sim_sd hK hR hw h1 h2 h3 h4 h5 h6
  jal rd off := k_at fun hK hR hw hl hS hc hs => by
    jcase; obtain ⟨h1, h2, h3, h4, h5⟩ := hS
    exact sim_jal hK hR h1 hw h2 h3 h4
  jalr rd rs := k_at fun {K C pc s t b} hK hR hw hl hS hc hs => by
    jcase; obtain ⟨rfl, h2, j, hj⟩ := hS
    have hb : s.b = K.base := hR.bb
    obtain ⟨t', ht, hr⟩ := sim_jalr hK hR h2 hw (by rw [hj, hR.w4])
    refine ⟨t', ht, ?_⟩
    have : s.ly.un ((s.x rs).toNat - s.b) = j := by rw [hj, hb, Nat.add_sub_cancel_left]; exact s.ly.inv j
    simp [this, CallProbe.wr]; exact hr
  bgeu a b off := k_at fun hK hR hw hl hS hc hs => by
    jcase; obtain ⟨h1, h2, ho⟩ := hS
    rcases ho with rfl | rfl | rfl
    · exact sim_bgeu8 hK hR hw h1 h2
    · exact sim_bgeu12 hK hR hw h1 h2
    · exact sim_bgeu16 hK hR hw h1 h2
  alu op rd a b := k_at fun hK hR hw hl hS hc hs => by
    jcase; obtain ⟨h1, h2, h3, h4, h5⟩ := hS; exact sim_aluW hK hR hw h1 h2 h3 h4 h5
  slli rd rs sh := k_at fun hK hR hw hl hS hc hs => by
    jcase; obtain ⟨h1, h2, h3⟩ := hS; exact sim_slliW hK hR hw h1 h2 h3
  lbu rd rs off := k_at fun hK hR hw hl hS hc hs => by
    jcase; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS; exact sim_lbuW hK hR hw h1 h2 h3 h4 h5 h6
  beq a b off := k_at fun hK hR hw hl hS hc hs => by
    jcase; obtain ⟨h1, h2, ho⟩ := hS
    rcases ho with rfl | rfl
    · exact sim_beq8 hK hR hw h1 h2
    · exact sim_beq28 hK hR hw h1 h2
  bltu a b off := k_at fun hK hR hw hl hS hc hs => by
    jcase; obtain ⟨h1, h2, rfl⟩ := hS; exact sim_bltu8 hK hR hw h1 h2
  blt a b off := k_at fun hK hR hw hl hS hc hs => by
    jcase; obtain ⟨h1, h2, rfl⟩ := hS; exact sim_blt8 hK hR hw h1 h2
  srli rd rs sh := k_at fun hK hR hw hl hS hc hs => by
    jcase; obtain ⟨h1, h2, h3⟩ := hS
    simp only [encJX] at hw; rw [encJ_srli _ _ _ h1 h2 h3] at hw
    exact sim_srliW hK hR hw h1 h2 h3
  bne a b off := k_at fun hK hR hw hl hS hc hs => by
    jcase; obtain ⟨h1, h2, rfl⟩ := hS
    simp only [encJX] at hw; rw [encJ_bne _ _ h1 h2] at hw
    exact sim_bne16 hK hR hw h1 h2
  sb rs2 rs1 off := k_at fun hK hR hw hl hS hc hs => by
    jcase; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
    simp only [encJX] at hw; rw [encJ_sb _ _ _ h1 h2 h3 h4] at hw
    exact sim_sbW hK hR hw h1 h2 h3 h4 h5 h6

theorem acc_ret {s : St} (a : (xval s.regs 1).toNat % 4 = 0) : Acc s (word (.jalr 0 1)) := by
  have e : word (.jalr 0 1) = BitVec.ofNat 32 (0 <<< 20 ||| 1 <<< 15 ||| 0 <<< 12 ||| 0 <<< 7 ||| 0x67) := by
    have := Bridge.g2_jalr (UInt64.ofNat 1) (by decide)
    simpa [word, encJX, encJ] using this
  obtain ⟨o, -, r, i⟩ := ifields 0 1 0 0 0x67 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [e]
  refine ⟨fun x => absurd (o.symm.trans x) (by decide),
    fun x => absurd (o.symm.trans x) (by decide), fun _ => ?_⟩
  have A : rs1N (BitVec.ofNat 32 (0 <<< 20 ||| 1 <<< 15 ||| 0 <<< 12 ||| 0 <<< 7 ||| 0x67)) = (1 : Fin 32) :=
    Fin.ext r
  rw [A, i]
  show (xval s.regs 1 + (BitVec.ofNat 12 0).signExtend 64).toNat % 4 = 0
  simpa using a

theorem kLaws : kTarget.Laws where
  blk_pos := by decide
  enc_len _ := rfl
  reg_map := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  kept_map r hr := by
    left; refine ⟨r, ?_, ?_, rfl, ?_⟩ <;>
      simp [kTarget, kMachine, riscvMapping] at hr <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  ram := by simp [kTarget, kMachine]
  lay_init K C h hv := by
    have hn : 4 * kTarget.blockLen * C.length = 4 * (rvLay K C).W.length := by simp [kTarget]
    rw [hn] at h
    exact ⟨⟨h.b4, h.blo, h.bhi, h.wlo, h.whi, h.cw, h.ibl, h.ibh, h.obl, h.obh, h.oc⟩, hv⟩
  m0_obs q a ha := by
    have e : (UInt64.ofNat a).toNat = a := by simp [Nat.mod_eq_of_lt ha]
    show (if (UInt64.ofNat a).toNat = q.ra then none else (q.s.mem[(UInt64.ofNat a).toNat]?).map _) =
      (if a = q.ra then none else q.s.mem[a]?).map _
    rw [e]; split <;> rfl
  inv_init K C q call code x sc ld hlen hbase hm0 hlo hhi hib hil hob hol := by
    obtain ⟨llo, lhi, lra, lbyte⟩ := ld
    have small : q.ra < 2 ^ 64 := by rw [lra]; exact call.returnAddress.toNat_lt
    have hidden : (kTarget.M.observe q).memory call.returnAddress = none := by
      show (if call.returnAddress.toNat = q.ra then none else _) = none
      rw [if_pos lra.symm]
    have not_at : ∀ (a : UInt64) (k : Nat), k < a.toNat + 0 + (2 ^ 64 - a.toNat) →
        (a + k.toUInt64).toNat = (a.toNat + k) % 2 ^ 64 := fun a k _ => by
      rw [UInt64.toNat_add]; simp
    have inside : ∀ (a : UInt64) (len : Nat), Present (kTarget.M.observe q) a len →
        a.toNat ≤ q.ra → q.ra < a.toNat + len → False := by
      intro a len pr h1 h2
      have := pr (q.ra - a.toNat) (by omega)
      have e : a + (q.ra - a.toNat).toUInt64 = call.returnAddress := by
        apply UInt64.toNat_inj.1
        have := a.toNat_lt
        rw [UInt64.toNat_add]; simp; omega
      rw [e, hidden] at this
      simp at this
    have inp : Present (kTarget.M.observe q) call.inputAddress x.length := by
      intro k hk
      have h := sc.inputLoaded
      unfold readMemory at h
      have : ∀ (l : List Nat) (r : List UInt8),
          l.mapM (fun o => (kTarget.M.observe q).memory (call.inputAddress + o.toUInt64)) = some r →
          ∀ o ∈ l, ((kTarget.M.observe q).memory (call.inputAddress + o.toUInt64)).isSome = true := by
        intro l
        induction l with
        | nil => intro _ _ o ho; cases ho
        | cons n l ih =>
          intro r hr o ho
          rw [List.mapM_cons] at hr
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
          obtain ⟨y, hy, z, hz, -⟩ := hr
          rcases List.mem_cons.1 ho with rfl | ho
          · rw [hy]; rfl
          · exact ih z hz o ho
      exact this _ _ h k (List.mem_range.2 hk)
    have nw : ¬ wok K (q.ra - q.ra % 8) := fun h => by
      unfold wok at h
      exact inside _ _ sc.workPresent (by omega) (by omega)
    have no : ¬ outB K q.ra := fun h => by
      unfold outB at h
      exact inside _ _ sc.outputPresent (by omega) (by omega)
    have ni : ¬ io K q.ra := fun h => by
      rcases h with h | h
      · exact inside _ _ inp (by omega) (by omega)
      · exact no h
    have pcb : K.base = (riscvObserve q.s).programCounter.toNat := hbase
    have len : code.length = 4 * C.length := by simpa [kTarget] using hlen
    have apart : q.ra + 4 ≤ K.base ∨ K.base + 4 * C.length ≤ q.ra := by
      have ap : call.returnAddress.toNat + 4 ≤ (riscvObserve q.s).programCounter.toNat ∨
          (riscvObserve q.s).programCounter.toNat + code.length ≤ call.returnAddress.toNat :=
        sc.returnOutsideCode
      omega
    refine ⟨fun a ha => ?_, lbyte, ?_, nw, no, ni, apart, ?_, ?_, small⟩
    · rw [hm0]
      show q.s.mem[a]? = (if a = q.ra then none else q.s.mem[a]?)
      rw [if_neg (by omega)]
    · rw [hm0]; exact if_pos rfl
    · rw [llo, hbase]; rfl
    · have pce : (kTarget.M.observe q).programCounter = (riscvObserve q.s).programCounter := rfl
      rw [pce] at hbase
      simp only [kTarget] at hlen
      omega
  steps := kSteps
  addi_ok := by
    intro K C s0 pc st q rd rs imm hl hR hC h1 h2 h3 h4
    have rel := relW_k hl hR
    have hK : (rvLay (back K q) C).Ok := lay_back hl.1
    have hWc : (rvLay (back K q) C).W[pc]? = some (encJ (.addi rd rs imm)) := by simp [hC, encJX]
    have acc : Acc q.s (word (.addi rd rs imm)) :=
      acc_other _ _ 0x13#7 (op_plain _ _ (by
        simp [encJX, encJ, Nano.V2B.I.enc, Nano.V2B.encIt, or7, sh7])) (by decide) (by decide) (by decide)
    obtain ⟨t', hr, hR'⟩ := sim_addiN hK rel hWc h1 h2 h3 h4
    obtain ⟨q', run, rl, -⟩ := kstep hl hR hC acc ⟨t', hr, hR'⟩
    exact ⟨q', run, rl⟩
  ret_ok := by
    intro K C s0 pc st q hl hR hC h4
    have rel := relW_k hl hR
    have hK : (rvLay (back K q) C).Ok := lay_back hl.1
    have hWc : (rvLay (back K q) C).W[pc]? = some (_root_.C.g2 _root_.C.g_103 0 0 (UInt64.ofNat 1) 0).toNat := by
      simp [hC, encJX, encJ]
    have hx1 : (xval q.s.regs 1).toNat % 4 = 0 := by
      have := rel.x 1
      rw [low_x] at this
      rw [this]; exact h4
    obtain ⟨t', v, hN⟩ := sim_ret hK rel (a := 1) (by omega) hWc (by omega)
    have hpc : pc < C.length := (List.getElem?_eq_some_iff.1 hC).1
    have eC : C[pc] = .jalr 0 1 := (List.getElem?_eq_some_iff.1 hC).2
    have mem_ : word (.jalr 0 1) ∈ decWords := hl.2 _ (eC ▸ List.getElem_mem hpc)
    have hb : K.base + 4 * C.length ≤ 0x100000000 := by
      have h := hl.1.bhi
      simpa using h
    have b4 : K.base % 4 = 0 := hl.1.b4
    have blo : 0x80000000 ≤ K.base := hl.1.blo
    have at_ : (BitVec.ofNat 64 (K.base + 4 * pc)).toNat = K.base + 4 * pc := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have here : q.s.regs.get? .PC = some (BitVec.ofNat 64 (K.base + 4 * pc)) :=
      (low_pc q.s).symm.trans rel.pc
    have hw : pc < (rvLay (back K q) C).W.length := by simpa using hpc
    have bytes : Proven.instrAt q.s (BitVec.ofNat 64 (K.base + 4 * pc)) (word (.jalr 0 1)) := by
      have := rel.code pc hw
      have e : (rvLay (back K q) C).W[pc] = encJX (.jalr 0 1) := by simp [eC]
      rw [e] at this
      exact this
    obtain ⟨t, u, npc, rd, w, mem, did_, nx⟩ := pick q.s (word (.jalr 0 1)) _ hR.cfg mem_ here
      (by rw [at_]; omega) (by rw [at_]; omega) (by rw [at_]; omega) bytes (acc_ret hx1)
    have same := retires_one hN.ret nx.ret
    subst same
    obtain ⟨-, -, -, -, -, -, -, lo_, hi_, -⟩ := hR.inv
    have tm : t.mem = q.s.mem := did_.mem.trans (nx.mem.symm.trans hN.mem)
    have goes : Goes q t := by
      refine ⟨⟨_, here, ?_, ?_⟩, hR.cfg.mach.priv, did_.step, did_.keeps, by rw [tm],
        fun _ _ => by rw [tm],
        moves_of q.s t (word (.jalr 0 1)) _ hR.cfg mem_ here (by rw [at_]; omega) (by rw [at_]; omega)
          (by rw [at_]; omega) bytes (acc_ret hx1) did_.step,
        known_of q.s (word (.jalr 0 1)) _ hR.cfg mem_ here (by rw [at_]; omega) (by rw [at_]; omega)
          (by rw [at_]; omega) bytes (acc_ret hx1)⟩
      · rw [at_, lo_]; omega
      · rw [at_, hi_]; omega
    have tx : ∀ j, xval t.regs j = xval q.s.regs j := fun j => by
      have e1 : xval t.regs j = getX t' j := by rw [did_.x, nx.x, low_x]
      rw [e1, hN.x, low_x]; simp
    refine ⟨{ q with s := t }, .step (qStep_of goes) .stop, ?_, ?_, ?_, did_.conf⟩
    · have tpc : t.regs.get? .PC = some (st.x 1).toBitVec := by
        rw [did_.pc, ← nx.pc]
        exact hN.pc
      show (riscvObserve t).programCounter = st.x 1
      simp [riscvObserve, tpc]
    · intro r
      show (riscvObserve t).register r = (riscvObserve q.s).register r
      by_cases hr : r = 0 ∨ 32 ≤ r
      · rw [reg_none _ hr, reg_none _ hr]
      · have h32 : r < 32 := by omega
        have h0 : (⟨r, h32⟩ : Fin 32) ≠ 0 := by intro e; simp [Fin.ext_iff] at e; omega
        have a := Proven.Top.obs_reg (cfg_low did_.conf) ⟨r, h32⟩ h0
        have b := Proven.Top.obs_reg (cfg_low hR.cfg) ⟨r, h32⟩ h0
        have l : ∀ x : St, (riscvObserve (low x)).register r = (riscvObserve x).register r := fun x =>
          (obs_reg_low (q := { q with s := x }) r).symm
        rw [← l t, ← l q.s]
        refine a.trans (Eq.trans ?_ b.symm)
        rw [low_x, low_x, tx]
    · funext a
      show (if a.toNat = q.ra then none else (t.mem[a.toNat]?).map _) =
        (if a.toNat = q.ra then none else (q.s.mem[a.toNat]?).map _)
      rw [tm]

end Link
