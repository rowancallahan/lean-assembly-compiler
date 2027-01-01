/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- What the instructions of the kernel do, that box.S does not use. -/
import Restricted.WayMem
import Restricted.WayOps
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted
open Proven (xval xset storeBytes)

theorem exec_andi {u : St} {m} (h : Mach u m) (i : BitVec 12) (r1 rd : BitVec 5) :
    execute (.Make_instruction_I (.ITYPE (i, reg r1, reg rd, .ANDI))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (xval u.regs r1.toFin &&& sign_extend (m := 64) i) } := by
  have hx := h.xs
  unfold reg; op_eval

theorem exec_sub {u : St} {m} (h : Mach u m) (r2 r1 rd : BitVec 5) :
    execute (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .SUB))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (xval u.regs r1.toFin - xval u.regs r2.toFin) } := by
  have hx := h.xs
  unfold reg; op_eval

theorem exec_or {u : St} {m} (h : Mach u m) (r2 r1 rd : BitVec 5) :
    execute (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .OR))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (xval u.regs r1.toFin ||| xval u.regs r2.toFin) } := by
  have hx := h.xs
  unfold reg; op_eval

theorem exec_slli {u : St} {m} (h : Mach u m) (k : BitVec 6) (r1 rd : BitVec 5) :
    execute (.Make_instruction_S (.SHIFTIOP (k, reg r1, reg rd, .SLLI))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (xval u.regs r1.toFin <<< k.toNat) } := by
  have hx := h.xs
  have e : Sail.BitVec.extractLsb k ((Functions.log2_xlen : Int) - 1).toNat 0 = k := by
    show BitVec.extractLsb 5 0 k = k
    exact BitVec.extractLsb'_eq_self
  unfold reg; op_eval
  all_goals simp only [shift_bits_left, e, BitVec.shiftLeft_eq']
  all_goals rfl

theorem exec_addiw {u : St} {m} (h : Mach u m) (i : BitVec 12) (r1 rd : BitVec 5) :
    execute (.Make_instruction_A (.ADDIW (i, reg r1, reg rd))) u = .ok (.Retire_Success ())
      { u with regs := (xset u.regs rd.toFin
          (sign_extend (m := 64) ((xval u.regs r1.toFin + sign_extend (m := 64) i).truncate 32))) } := by
  have hx := h.xs
  unfold reg; op_eval

/-- a jump that links: `jal rd` -/
theorem exec_jal {u : St} {m} (h : Mach u m) (i : BitVec 21) (rd : BitVec 5) (pc np : BitVec 64)
    (hpc : u.regs.get? .PC = some pc) (hnp : u.regs.get? .nextPC = some np)
    (al : (pc + sign_extend (m := 64) i).toNat % 4 = 0) :
    execute (.Make_instruction_J (.JAL (i, reg rd))) u = .ok (.Retire_Success ())
      { u with regs := xset (u.regs.insert .nextPC (pc + sign_extend (m := 64) i)) rd.toFin np } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.mseccfg
  have hx := h.xs
  have a0 := Proven.access0 al; have a1 := Proven.access1 al
  unfold reg
  sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits]
    [*, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not]
  all_goals rfl

/-- `jalr rd, imm(rs1)` to a target of the form 4n: the call through a register -/
theorem exec_jalr_link {u : St} {m} (h : Mach u m) (i : BitVec 12) (rs1 rd : BitVec 5)
    (to_ np : BitVec 64) (ht : xval u.regs rs1.toFin + sign_extend (m := 64) i = to_)
    (al : to_.toNat % 4 = 0) (hnp : u.regs.get? .nextPC = some np) :
    execute (.Make_instruction_J (.JALR (i, reg rs1, reg rd))) u = .ok (.Retire_Success ())
      { u with regs := xset (u.regs.insert .nextPC to_) rd.toFin np } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.mseccfg
  have hx := h.xs
  have e : Sail.BitVec.update to_ 0 0#1 = to_ := Proven.update0_even to_ (by omega)
  unfold reg
  sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits]
    [*, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not]

  all_goals rfl

def taken (op : bop) (a b : BitVec 64) : Bool :=
  match op with
  | .BEQ => a == b
  | .BNE => a != b
  | .BLT => zopz0zI_s a b
  | .BGE => zopz0zKzJ_s a b
  | .BLTU => zopz0zI_u a b
  | .BGEU => zopz0zKzJ_u a b

theorem exec_branch {u : St} {m} (h : Mach u m) (i : BitVec 13) (r2 r1 : BitVec 5) (op : bop)
    (pc : BitVec 64) (hpc : u.regs.get? .PC = some pc)
    (al : (pc + sign_extend (m := 64) i).toNat % 4 = 0) :
    execute (.Make_instruction_B (.BTYPE (i, reg r2, reg r1, op))) u = .ok (.Retire_Success ())
      (if taken op (xval u.regs r1.toFin) (xval u.regs r2.toFin)
       then { u with regs := u.regs.insert .nextPC (pc + sign_extend (m := 64) i) } else u) := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.mseccfg
  have hx := h.xs
  have a0 := Proven.access0 al; have a1 := Proven.access1 al
  unfold reg
  by_cases c : taken op (xval u.regs r1.toFin) (xval u.regs r2.toFin) = true
  all_goals
    first | rw [if_pos c] | rw [if_neg c]
    cases op <;> simp only [taken, Bool.not_eq_true] at c <;>
      sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits]
        [*, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not]
    all_goals rfl

/-- a byte the kernel may reach: in RAM, free of the PMP -/
structure Byte1 (s : St) (a : BitVec 64) (acc : MemoryAccessType mem_payload) : Prop where
  low : 0x80000000 ≤ a.toNat
  top : a.toNat + 1 ≤ 0x100000000
  pmp : PmpFree s a 1 acc

theorem load8 (b : BitVec 8) :
    extend_value true (Sail.BitVec.updateSubrange (0#8) 7 0 (BitVec.setWidth 8 b)) = b.setWidth 64 := by
  have e : Sail.BitVec.updateSubrange (0#8) 7 0 (BitVec.setWidth 8 b) = b := by
    ext i hi; simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']
  rw [e]
  simp [extend_value, zero_extend, Sail.BitVec.zeroExtend]

theorem exec_lbu {u : St} {m} (h : Mach u m) (imm : BitVec 12) (r1 rd : BitVec 5) (a : BitVec 64)
    (b : BitVec 8) (ha : xval u.regs r1.toFin + imm.signExtend 64 = a) (d : Byte1 u a (.Load .Data))
    (b0 : u.mem[a.toNat]? = some b) :
    execute (.Make_instruction_L (.LOAD (imm, reg r1, reg rd, true, 1))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (b.setWidth 64) } := by
  have rs : range_subset a 1#64 0#64 0x100000000#64 = true := in_low (by decide) d.top
  have addr : xval u.regs r1.toFin + sign_extend (m := 64) imm = a := ha
  have al : a.toNat % 1 = 0 := Nat.mod_one _
  have pg : split_on_page_boundary (bits_of_virtaddr (pm_transform_PA (.Virtaddr a) 0)) 1 u =
      .ok ((1 : Int), (0 : Int)) u := Proven.page1 u _
  have av : is_aligned_vaddr (.Virtaddr a) 1 = true := by
    simp [is_aligned_vaddr, Nat.mod_one]
  have ap : is_aligned_paddr (.Physaddr a) 1 = true := by
    simp [is_aligned_paddr, Nat.mod_one]
  have := d.low; have := d.top
  have pm : pmpCheck (.Physaddr (BitVec.addInt (bits_of_physaddr (.Physaddr (zero_extend
      (bits_of_virtaddr (pm_transform_PA (.Virtaddr a) 0))))) 0)) 1 (.Load .Data) .Machine u =
      .ok none u := by
    simp only [Proven.pm_transform_PA_0, Proven.bits_of_virtaddr_mk, Proven.zero_extend_64,
      Proven.bits_of_physaddr_mk, Proven.addInt_zero]
    exact d.pmp u rfl rfl
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.mprv; have := h.pma
  have := h.htif; have := h.mseccfg
  have hx := h.xs
  unfold reg
  sail_eval frozen[LeanRV64D.Functions.pmpCheck, LeanRV64D.Functions.range_subset,
      LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits,
      LeanRV64D.Functions.split_on_page_boundary]
    [*, addr, Proven.rX_bits_ok, Proven.wX_bits_ok, av, ap, pg, rs, pm, ram, hartSupports,
      matching_pma_region, matching_pma_region_bits_range, override_PMA, Functions.not]
  all_goals (simp only [load8]; rfl)

theorem exec_sb {u : St} {m} (h : Mach u m) (imm : BitVec 12) (r2 r1 : BitVec 5) (a : BitVec 64)
    (ha : xval u.regs r1.toFin + imm.signExtend 64 = a) (d : Byte1 u a (.Store .Data)) :
    execute (.Make_instruction_S (.STORE (imm, reg r2, reg r1, 1))) u = .ok (.Retire_Success ())
      { u with mem := u.mem.insert a.toNat ((xval u.regs r2.toFin).setWidth 8) } := by
  have rs : range_subset a 1#64 0#64 0x100000000#64 = true := in_low (by decide) d.top
  have addr : xval u.regs r1.toFin + sign_extend (m := 64) imm = a := ha
  have pg : split_on_page_boundary (bits_of_virtaddr (pm_transform_PA (.Virtaddr a) 0)) 1 u =
      .ok ((1 : Int), (0 : Int)) u := Proven.page1 u _
  have av : is_aligned_vaddr (.Virtaddr a) 1 = true := by
    simp [is_aligned_vaddr, Nat.mod_one]
  have ap : is_aligned_paddr (.Physaddr a) 1 = true := by
    simp [is_aligned_paddr, Nat.mod_one]
  have := d.low; have := d.top
  have pm : pmpCheck (.Physaddr (BitVec.addInt (bits_of_physaddr (.Physaddr (zero_extend
      (bits_of_virtaddr (pm_transform_PA (.Virtaddr a) 0))))) 0)) 1 (.Store .Data) .Machine u =
      .ok none u := by
    simp only [Proven.pm_transform_PA_0, Proven.bits_of_virtaddr_mk, Proven.zero_extend_64,
      Proven.bits_of_physaddr_mk, Proven.addInt_zero]
    exact d.pmp u rfl rfl
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.mprv; have := h.pma
  have := h.htif; have := h.mseccfg
  have hx := h.xs
  unfold reg
  sail_eval frozen[LeanRV64D.Functions.pmpCheck, LeanRV64D.Functions.range_subset,
      LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.split_on_page_boundary]
    [*, addr, Proven.rX_bits_ok, av, ap, pg, rs, pm, ram, hartSupports, matching_pma_region,
      matching_pma_region_bits_range, override_PMA, Functions.not]
  all_goals rfl

/-- `csrr rd, mhartid / pmpcfg0 / pmpcfg2` and `fence.i` -/
theorem exec_csrr_mhartid {u : St} {m} (h : Mach u m) (rd : BitVec 5) (v : BitVec 64)
    (hv : u.regs.get? .mhartid = some v) :
    execute (.Make_instruction_C (.CSRReg (0xF14#12, reg 0#5, reg rd, .CSRRS))) u =
      .ok (.Retire_Success ()) { u with regs := xset u.regs rd.toFin v } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  unfold reg; op_eval

theorem exec_fencei {u : St} {m} (h : Mach u m) (i : BitVec 12) (r1 rd : BitVec 5) :
    execute (.Make_instruction_F (.FENCEI (i, reg r1, reg rd))) u = .ok (.Retire_Success ()) u := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  unfold reg; op_eval

/-- the PMP is as after a reset: reading its first settings gives 0 -/
theorem exec_csrr_pmpcfg {u : St} {m} (h : Mach u m) (rd : BitVec 5) (csr : BitVec 12)
    (hc : csr = 0x3A0#12 ∨ csr = 0x3A2#12)
    (off : u.regs.get? .pmpcfg_n = some (Vector.replicate 64 0#8)) :
    execute (.Make_instruction_C (.CSRReg (csr, reg 0#5, reg rd, .CSRRS))) u =
      .ok (.Retire_Success ()) { u with regs := xset u.regs rd.toFin 0#64 } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  rcases hc with rfl | rfl <;> (unfold reg; op_eval)

/-- the one word store of the kernel: to QEMU's exit device. In the model that is plain memory. -/
theorem exec_sw_exit {u : St} {m} (h : Mach u m) (imm : BitVec 12) (r2 r1 : BitVec 5)
    (ha : xval u.regs r1.toFin + imm.signExtend 64 = 0x100000#64)
    (free : PmpFree u 0x100000#64 4 (.Store .Data)) :
    execute (.Make_instruction_S (.STORE (imm, reg r2, reg r1, 4))) u = .ok (.Retire_Success ())
      { u with mem := storeBytes u.mem 0x100000 [(xval u.regs r2.toFin).extractLsb' 0 8,
          (xval u.regs r2.toFin).extractLsb' 8 8, (xval u.regs r2.toFin).extractLsb' 16 8,
          (xval u.regs r2.toFin).extractLsb' 24 8] } := by
  have rs : range_subset 0x100000#64 4#64 0#64 0x100000000#64 = true := in_low (by decide) (by decide)
  have addr : xval u.regs r1.toFin + sign_extend (m := 64) imm = 0x100000#64 := ha
  have pg : split_on_page_boundary (bits_of_virtaddr (pm_transform_PA (.Virtaddr 0x100000#64) 0))
      4 u = .ok ((4 : Int), (0 : Int)) u := by
    simp only [Proven.pm_transform_PA_0, Proven.bits_of_virtaddr_mk]
    rfl
  have pg' : split_on_page_boundary 0x100000#64 4 u = .ok ((4 : Int), (0 : Int)) u := by rfl
  have pm' : pmpCheck (.Physaddr 0x100000#64) 4 (.Store .Data) .Machine u = .ok none u :=
    free u rfl rfl
  have av : is_aligned_vaddr (.Virtaddr 0x100000#64) 4 = true := by rfl
  have ap : is_aligned_paddr (.Physaddr 0x100000#64) 4 = true := by rfl
  have pm : pmpCheck (.Physaddr (BitVec.addInt (bits_of_physaddr (.Physaddr (zero_extend
      (bits_of_virtaddr (pm_transform_PA (.Virtaddr 0x100000#64) 0))))) 0)) 4 (.Store .Data)
      .Machine u = .ok none u := by
    simp only [Proven.pm_transform_PA_0, Proven.bits_of_virtaddr_mk, Proven.zero_extend_64,
      Proven.bits_of_physaddr_mk, Proven.addInt_zero]
    exact free u rfl rfl
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.mprv; have := h.pma
  have := h.htif; have := h.mseccfg
  have hx := h.xs
  unfold reg
  sail_eval frozen[LeanRV64D.Functions.pmpCheck, LeanRV64D.Functions.range_subset,
      LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.split_on_page_boundary]
    [*, addr, Proven.rX_bits_ok, av, ap, pg, pg', rs, pm, pm', ram, hartSupports, matching_pma_region,
      matching_pma_region_bits_range, override_PMA, Functions.not]
  have b : ∀ (x : BitVec 64) (k : Nat), k + 8 ≤ 32 →
      (BitVec.setWidth 32 x).extractLsb' k 8 = x.extractLsb' k 8 := by
    intro x k hk; ext l hl; simp; omega
  all_goals (simp only [b _ 0 (by decide), b _ 8 (by decide), b _ 16 (by decide),
    b _ 24 (by decide)]; rfl)

/-- the write also stops this instruction from counting itself -/
theorem exec_csrw_minstret {u : St} {m} (h : Mach u m) :
    execute (csrw 0xB02#12 0#5) u = .ok (.Retire_Success ())
      { u with regs := (u.regs.insert .minstret 0#64).insert .minstret_increment false } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨r, hr⟩ := h.minstret
  csr_eval
  refine congrArg (fun v => EStateM.Result.ok RETIRE_SUCCESS
    { u with regs := (u.regs.insert .minstret v).insert .minstret_increment false }) ?_
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have x0 : xval u.regs 0 = 0#64 := rfl
  rw [x0]
  show (Sail.BitVec.updateSubrange' r 0 64 (0#64)).getLsbD i = (0#64 : BitVec 64).getLsbD i
  simp [Sail.BitVec.updateSubrange', hi]

theorem exec_csrw_mcause {u : St} {m} (h : Mach u m) :
    execute (csrw 0x342#12 0#5) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .mcause 0#64 } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  csr_run

theorem exec_csrw_mtval {u : St} {m} (h : Mach u m) :
    execute (csrw 0x343#12 0#5) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .mtval 0#64 } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  csr_run

end Restricted
