/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- One lemma for each instruction form of box.S and kernel.S: it writes the same on two states that
agree. Each rests on the `exec_` lemma of Restricted/ for that form. -/
import Clock.Step

namespace ClockSteps
open LeanRV64D LeanRV64D.Functions Sail Restricted Box
open Restricted.Kernel
open Proven (xregs xval xset storeBytes le8)

set_option maxRecDepth 1000000

/-- register `j` reads the same: it is not t1, or t1 is not loose now -/
abbrev Rd (E : List Register) (j : Fin 32) : Prop := j ≠ 6 ∨ Register.x6 ∉ E

variable {E : List Register} {u u' : St} {m : BitVec 64} (a : Agree E u u') (sub : E ⊆ loose)
  (h : Mach u m)
include a sub h

theorem writes {i} (F : Proven.Regs → Proven.Regs) (f : Write F)
    (e : execute i u = .ok (.Retire_Success ()) { u with regs := F u.regs })
    (e' : execute i u' = .ok (.Retire_Success ()) { u' with regs := F u'.regs }) : Same i u u' :=
  ⟨F, id, f, e, e'⟩

theorem lui_same (i : BitVec 20) (rd : BitVec 5) :
    Same (.Make_instruction_U (.UTYPE (i, reg rd, .LUI))) u u' :=
  writes a sub h _ (Write.xset _ _) (exec_lui h i rd) (exec_lui (a.mach sub h) i rd)

theorem auipc_same (i : BitVec 20) (rd : BitVec 5) (pc : BitVec 64) (hpc : u.regs.get? .PC = some pc) :
    Same (.Make_instruction_U (.UTYPE (i, reg rd, .AUIPC))) u u' :=
  writes a sub h _ (Write.xset _ _) (exec_auipc h i rd pc hpc)
    (exec_auipc (a.mach sub h) i rd pc ((a.fixed sub _ (by decide)).trans hpc))

theorem addi_same (i : BitVec 12) (r1 rd : BitVec 5) (o : Rd E r1.toFin) :
    Same (.Make_instruction_I (.ITYPE (i, reg r1, reg rd, .ADDI))) u u' := by
  refine writes a sub h _ (Write.xset rd.toFin (xval u.regs r1.toFin + sign_extend (m := 64) i))
    (exec_addi h i r1 rd) ?_
  rw [exec_addi (a.mach sub h), a.x sub _ o]

theorem andi_same (i : BitVec 12) (r1 rd : BitVec 5) (o : Rd E r1.toFin) :
    Same (.Make_instruction_I (.ITYPE (i, reg r1, reg rd, .ANDI))) u u' := by
  refine writes a sub h _ (Write.xset rd.toFin (xval u.regs r1.toFin &&& sign_extend (m := 64) i))
    (exec_andi h i r1 rd) ?_
  rw [exec_andi (a.mach sub h), a.x sub _ o]

theorem add_same (r2 r1 rd : BitVec 5) (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
    Same (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .ADD))) u u' := by
  refine writes a sub h _ (Write.xset rd.toFin (xval u.regs r1.toFin + xval u.regs r2.toFin))
    (exec_add h r2 r1 rd) ?_
  rw [exec_add (a.mach sub h), a.x sub _ o1, a.x sub _ o2]

theorem sub_same (r2 r1 rd : BitVec 5) (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
    Same (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .SUB))) u u' := by
  refine writes a sub h _ (Write.xset rd.toFin (xval u.regs r1.toFin - xval u.regs r2.toFin))
    (exec_sub h r2 r1 rd) ?_
  rw [exec_sub (a.mach sub h), a.x sub _ o1, a.x sub _ o2]

theorem or_same (r2 r1 rd : BitVec 5) (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
    Same (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .OR))) u u' := by
  refine writes a sub h _ (Write.xset rd.toFin (xval u.regs r1.toFin ||| xval u.regs r2.toFin))
    (exec_or h r2 r1 rd) ?_
  rw [exec_or (a.mach sub h), a.x sub _ o1, a.x sub _ o2]

theorem slli_same (k : BitVec 6) (r1 rd : BitVec 5) (o : Rd E r1.toFin) :
    Same (.Make_instruction_S (.SHIFTIOP (k, reg r1, reg rd, .SLLI))) u u' := by
  refine writes a sub h _ (Write.xset rd.toFin (xval u.regs r1.toFin <<< k.toNat))
    (exec_slli h k r1 rd) ?_
  rw [exec_slli (a.mach sub h), a.x sub _ o]

theorem srli2_same (r1 rd : BitVec 5) (o : Rd E r1.toFin) :
    Same (.Make_instruction_S (.SHIFTIOP (2#6, reg r1, reg rd, .SRLI))) u u' := by
  refine writes a sub h _ (Write.xset rd.toFin (xval u.regs r1.toFin >>> 2)) (exec_srli2 h r1 rd) ?_
  rw [exec_srli2 (a.mach sub h), a.x sub _ o]

theorem addiw_same (i : BitVec 12) (r1 rd : BitVec 5) (o : Rd E r1.toFin) :
    Same (.Make_instruction_A (.ADDIW (i, reg r1, reg rd))) u u' := by
  refine writes a sub h _ (Write.xset rd.toFin
    (sign_extend (m := 64) ((xval u.regs r1.toFin + sign_extend (m := 64) i).truncate 32)))
    (exec_addiw h i r1 rd) ?_
  rw [exec_addiw (a.mach sub h), a.x sub _ o]

theorem jal_same (i : BitVec 21) (rd : BitVec 5) (pc np : BitVec 64) (hpc : u.regs.get? .PC = some pc)
    (hnp : u.regs.get? .nextPC = some np) (al : (pc + sign_extend (m := 64) i).toNat % 4 = 0) :
    Same (.Make_instruction_J (.JAL (i, reg rd))) u u' :=
  writes a sub h _ ((Write.xset rd.toFin np).comp
      (Write.insert .nextPC (pc + sign_extend (m := 64) i) (by decide)))
    (exec_jal h i rd pc np hpc hnp al)
    (exec_jal (a.mach sub h) i rd pc np ((a.fixed sub _ (by decide)).trans hpc)
      ((a.fixed sub _ (by decide)).trans hnp) al)

theorem jalr_same (rs1 : BitVec 5) (t : BitVec 64) (ht : xval u.regs rs1.toFin = t)
    (o : Rd E rs1.toFin) (al : t.toNat % 4 = 0) (next_ : ∃ v, u.regs.get? .nextPC = some v) :
    Same (.Make_instruction_J (.JALR (0#12, reg rs1, reg 0#5))) u u' :=
  writes a sub h _ (Write.insert .nextPC t (by decide)) (exec_jalr h rs1 t ht al next_)
    (exec_jalr (a.mach sub h) rs1 t ((a.x sub _ o).trans ht) al
      (next_.imp fun _ e => (a.fixed sub _ (by decide)).trans e))

theorem jalr_link_same (i : BitVec 12) (rs1 rd : BitVec 5) (to_ np : BitVec 64)
    (ht : xval u.regs rs1.toFin + sign_extend (m := 64) i = to_) (o : Rd E rs1.toFin)
    (al : to_.toNat % 4 = 0) (hnp : u.regs.get? .nextPC = some np) :
    Same (.Make_instruction_J (.JALR (i, reg rs1, reg rd))) u u' :=
  writes a sub h _ ((Write.xset rd.toFin np).comp (Write.insert .nextPC to_ (by decide)))
    (exec_jalr_link h i rs1 rd to_ np ht al hnp)
    (exec_jalr_link (a.mach sub h) i rs1 rd to_ np (by rw [a.x sub _ o]; exact ht) al
      ((a.fixed sub _ (by decide)).trans hnp))

theorem branch_same (i : BitVec 13) (r2 r1 : BitVec 5) (op : bop) (pc : BitVec 64)
    (hpc : u.regs.get? .PC = some pc) (al : (pc + sign_extend (m := 64) i).toNat % 4 = 0)
    (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
    Same (.Make_instruction_B (.BTYPE (i, reg r2, reg r1, op))) u u' := by
  have e := exec_branch h i r2 r1 op pc hpc al
  have e' := exec_branch (a.mach sub h) i r2 r1 op pc ((a.fixed sub _ (by decide)).trans hpc) al
  rw [a.x sub _ o1, a.x sub _ o2] at e'
  by_cases c : taken op (xval u.regs r1.toFin) (xval u.regs r2.toFin) = true
  · rw [if_pos c] at e e'
    exact writes a sub h _ (Write.insert .nextPC (pc + sign_extend (m := 64) i) (by decide)) e e'
  · rw [if_neg c] at e e'
    exact writes a sub h id Write.id e e'

theorem fencei_same (i : BitVec 12) (r1 rd : BitVec 5) :
    Same (.Make_instruction_F (.FENCEI (i, reg r1, reg rd))) u u' :=
  writes a sub h id Write.id (exec_fencei h i r1 rd) (exec_fencei (a.mach sub h) i r1 rd)

/-! ## memory -/

theorem data {x acc} (d : Data u x acc) : Data u' x acc := ⟨d.align, d.low, d.top, a.pmpFree sub d.pmp⟩
theorem byte1 {x acc} (d : Byte1 u x acc) : Byte1 u' x acc := ⟨d.low, d.top, a.pmpFree sub d.pmp⟩

theorem sd_same (imm : BitVec 12) (r2 r1 : BitVec 5) (x : BitVec 64)
    (hx : xval u.regs r1.toFin + imm.signExtend 64 = x) (d : Data u x (.Store .Data))
    (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
    Same (.Make_instruction_S (.STORE (imm, .Regidx r2, .Regidx r1, 8))) u u' := by
  refine ⟨id, (storeBytes · x.toNat (le8 (xval u.regs r2.toFin))), Write.id, exec_sd h imm r2 r1 x hx d, ?_⟩
  rw [exec_sd (a.mach sub h) imm r2 r1 x (by rw [a.x sub _ o1]; exact hx) (data a sub h d),
    a.x sub _ o2]; rfl

theorem sb_same (imm : BitVec 12) (r2 r1 : BitVec 5) (x : BitVec 64)
    (hx : xval u.regs r1.toFin + imm.signExtend 64 = x) (d : Byte1 u x (.Store .Data))
    (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
    Same (.Make_instruction_S (.STORE (imm, reg r2, reg r1, 1))) u u' := by
  refine ⟨id, (·.insert x.toNat ((xval u.regs r2.toFin).setWidth 8)), Write.id,
    exec_sb h imm r2 r1 x hx d, ?_⟩
  rw [exec_sb (a.mach sub h) imm r2 r1 x (by rw [a.x sub _ o1]; exact hx) (byte1 a sub h d),
    a.x sub _ o2]; rfl

theorem sw_exit_same (imm : BitVec 12) (r2 r1 : BitVec 5)
    (hx : xval u.regs r1.toFin + imm.signExtend 64 = 0x100000#64)
    (free : PmpFree u 0x100000#64 4 (.Store .Data)) (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
    Same (.Make_instruction_S (.STORE (imm, reg r2, reg r1, 4))) u u' := by
  refine ⟨id, (storeBytes · 0x100000 [(xval u.regs r2.toFin).extractLsb' 0 8,
    (xval u.regs r2.toFin).extractLsb' 8 8, (xval u.regs r2.toFin).extractLsb' 16 8,
    (xval u.regs r2.toFin).extractLsb' 24 8]), Write.id, exec_sw_exit h imm r2 r1 hx free, ?_⟩
  rw [exec_sw_exit (a.mach sub h) imm r2 r1 (by rw [a.x sub _ o1]; exact hx) (a.pmpFree sub free),
    a.x sub _ o2]; rfl

theorem ld_same (imm : BitVec 12) (r1 rd : BitVec 5) (x v : BitVec 64)
    (hx : xval u.regs r1.toFin + imm.signExtend 64 = x) (d : Data u x (.Load .Data))
    (word : Word u.mem x.toNat v) (o : Rd E r1.toFin) :
    Same (.Make_instruction_L (.LOAD (imm, reg r1, reg rd, false, 8))) u u' := by
  have go : ∀ (w : St) (hw : Mach w m), xval w.regs r1.toFin + imm.signExtend 64 = x →
      Data w x (.Load .Data) → w.mem = u.mem →
      execute (.Make_instruction_L (.LOAD (imm, reg r1, reg rd, false, 8))) w = .ok (.Retire_Success ())
        { w with regs := xset w.regs rd.toFin v } := fun w hw hx d e =>
    exec_ld hw imm r1 rd x v hx d (by rw [e]; exact word 0 (by decide)) (by rw [e]; exact word 1 (by decide))
      (by rw [e]; exact word 2 (by decide)) (by rw [e]; exact word 3 (by decide))
      (by rw [e]; exact word 4 (by decide)) (by rw [e]; exact word 5 (by decide))
      (by rw [e]; exact word 6 (by decide)) (by rw [e]; exact word 7 (by decide))
  exact writes a sub h _ (Write.xset rd.toFin v) (go u h hx d rfl)
    (go u' (a.mach sub h) (by rw [a.x sub _ o]; exact hx) (data a sub h d) a.mem)

theorem lbu_same (imm : BitVec 12) (r1 rd : BitVec 5) (x : BitVec 64) (b : BitVec 8)
    (hx : xval u.regs r1.toFin + imm.signExtend 64 = x) (d : Byte1 u x (.Load .Data))
    (b0 : u.mem[x.toNat]? = some b) (o : Rd E r1.toFin) :
    Same (.Make_instruction_L (.LOAD (imm, reg r1, reg rd, true, 1))) u u' :=
  writes a sub h _ (Write.xset rd.toFin (b.setWidth 64)) (exec_lbu h imm r1 rd x b hx d b0)
    (exec_lbu (a.mach sub h) imm r1 rd x b (by rw [a.x sub _ o]; exact hx) (byte1 a sub h d)
      (by rw [a.mem]; exact b0))

/-! ## reading and writing CSRs -/

theorem csrr_mscratch_same (rd : BitVec 5) (v : BitVec 64) (hv : u.regs.get? .mscratch = some v) :
    Same (.Make_instruction_C (.CSRReg (0x340#12, reg 0#5, reg rd, .CSRRS))) u u' :=
  writes a sub h _ (Write.xset rd.toFin v) (exec_csrr_mscratch h rd v hv)
    (exec_csrr_mscratch (a.mach sub h) rd v ((a.fixed sub _ (by decide)).trans hv))

theorem csrr_mepc_same (rd : BitVec 5) (v : BitVec 64) (hv : u.regs.get? .mepc = some v) :
    Same (.Make_instruction_C (.CSRReg (0x341#12, reg 0#5, reg rd, .CSRRS))) u u' :=
  writes a sub h _ (Write.xset rd.toFin (Sail.BitVec.update v 0 0#1)) (exec_csrr_mepc h rd v hv)
    (exec_csrr_mepc (a.mach sub h) rd v ((a.fixed sub _ (by decide)).trans hv))

theorem csrr_mcause_same (rd : BitVec 5) (v : BitVec 64) (hv : u.regs.get? .mcause = some v) :
    Same (.Make_instruction_C (.CSRReg (0x342#12, reg 0#5, reg rd, .CSRRS))) u u' :=
  writes a sub h _ (Write.xset rd.toFin v) (exec_csrr_mcause h rd v hv)
    (exec_csrr_mcause (a.mach sub h) rd v ((a.fixed sub _ (by decide)).trans hv))

theorem csrr_mtval_same (rd : BitVec 5) (v : BitVec 64) (hv : u.regs.get? .mtval = some v) :
    Same (.Make_instruction_C (.CSRReg (0x343#12, reg 0#5, reg rd, .CSRRS))) u u' :=
  writes a sub h _ (Write.xset rd.toFin v) (exec_csrr_mtval h rd v hv)
    (exec_csrr_mtval (a.mach sub h) rd v ((a.fixed sub _ (by decide)).trans hv))

theorem csrr_mhartid_same (rd : BitVec 5) (v : BitVec 64) (hv : u.regs.get? .mhartid = some v) :
    Same (.Make_instruction_C (.CSRReg (0xF14#12, reg 0#5, reg rd, .CSRRS))) u u' :=
  writes a sub h _ (Write.xset rd.toFin v) (exec_csrr_mhartid h rd v hv)
    (exec_csrr_mhartid (a.mach sub h) rd v ((a.fixed sub _ (by decide)).trans hv))

theorem csrr_pmpcfg_same (rd : BitVec 5) (csr : BitVec 12) (hc : csr = 0x3A0#12 ∨ csr = 0x3A2#12)
    (off : u.regs.get? .pmpcfg_n = some (Vector.replicate 64 0#8)) :
    Same (.Make_instruction_C (.CSRReg (csr, reg 0#5, reg rd, .CSRRS))) u u' :=
  writes a sub h _ (Write.xset rd.toFin 0#64) (exec_csrr_pmpcfg h rd csr hc off)
    (exec_csrr_pmpcfg (a.mach sub h) rd csr hc ((a.fixed sub _ (by decide)).trans off))

theorem swap_same (v : BitVec 64) (hv : u.regs.get? .mscratch = some v) (o : Rd E 31) :
    Same (.Make_instruction_C (.CSRReg (0x340#12, reg 31#5, reg 31#5, .CSRRW))) u u' := by
  refine writes a sub h _ ((Write.xset 31 v).comp (Write.insert .mscratch (xval u.regs 31) (by decide)))
    (exec_swap h v hv) ?_
  rw [exec_swap (a.mach sub h) v ((a.fixed sub _ (by decide)).trans hv), a.x sub _ o]; rfl

theorem csrw_mscratch_same (r : BitVec 5) (o : Rd E r.toFin) :
    Same (csrw 0x340#12 r) u u' := by
  refine writes a sub h _ (Write.insert .mscratch (xval u.regs r.toFin) (by decide))
    (exec_csrw_mscratch h r) ?_
  rw [exec_csrw_mscratch (a.mach sub h), a.x sub _ o]

/-- a write of a CSR whose new value is the register's -/
theorem csrw_mtvec_same (r : BitVec 5) (o : Rd E r.toFin)
    (hz : _get_Mtvec_Mode (Mk_Mtvec (xval u.regs r.toFin)) = 0#2)
    (old : ∃ v, u.regs.get? .mtvec = some v) : Same (csrw 0x305#12 r) u u' := by
  refine writes a sub h _ (Write.insert .mtvec (xval u.regs r.toFin) (by decide))
    (exec_csrw_mtvec h r hz old) ?_
  rw [exec_csrw_mtvec (a.mach sub h) r (by rw [a.x sub _ o]; exact hz)
    (old.imp fun _ e => (a.fixed sub _ (by decide)).trans e), a.x sub _ o]

theorem csrw_mepc_same (r : BitVec 5) (o : Rd E r.toFin) (hz : (xval u.regs r.toFin).toNat % 2 = 0)
    (old : ∃ v, u.regs.get? .mepc = some v) : Same (csrw 0x341#12 r) u u' := by
  refine writes a sub h _ (Write.insert .mepc (xval u.regs r.toFin) (by decide))
    (exec_csrw_mepc h r hz old) ?_
  rw [exec_csrw_mepc (a.mach sub h) r (by rw [a.x sub _ o]; exact hz)
    (old.imp fun _ e => (a.fixed sub _ (by decide)).trans e), a.x sub _ o]

theorem csrw_medeleg_same (r : BitVec 5) (o : Rd E r.toFin) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ v, u.regs.get? .medeleg = some v) : Same (csrw 0x302#12 r) u u' :=
  writes a sub h _ (Write.insert .medeleg 0#64 (by decide)) (exec_csrw_medeleg h r hz old)
    (exec_csrw_medeleg (a.mach sub h) r ((a.x sub _ o).trans hz)
      (old.imp fun _ e => (a.fixed sub _ (by decide)).trans e))

theorem csrw_mideleg_same (r : BitVec 5) (o : Rd E r.toFin) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ v, u.regs.get? .mideleg = some v) : Same (csrw 0x303#12 r) u u' :=
  writes a sub h _ (Write.insert .mideleg 0#64 (by decide)) (exec_csrw_mideleg h r hz old)
    (exec_csrw_mideleg (a.mach sub h) r ((a.x sub _ o).trans hz)
      (old.imp fun _ e => (a.fixed sub _ (by decide)).trans e))

theorem csrw_satp_same (r : BitVec 5) (o : Rd E r.toFin) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ v, u.regs.get? .satp = some v) : Same (csrw 0x180#12 r) u u' :=
  writes a sub h _ (Write.insert .satp 0#64 (by decide)) (exec_csrw_satp h r hz old)
    (exec_csrw_satp (a.mach sub h) r ((a.x sub _ o).trans hz)
      (old.imp fun _ e => (a.fixed sub _ (by decide)).trans e))

theorem csrw_pmpaddr0_same (r : BitVec 5) (o : Rd E r.toFin) (v : Vector (BitVec 64) 64)
    (hv : u.regs.get? .pmpaddr_n = some v) (c : Vector (BitVec 8) 64)
    (hc : u.regs.get? .pmpcfg_n = some c) (c0 : c[0] = 0#8) (c1 : c[1] = 0#8) :
    Same (csrw 0x3b0#12 r) u u' := by
  refine writes a sub h _ (Write.insert .pmpaddr_n (vectorUpdate v 0 (pmpKeep (xval u.regs r.toFin)))
    (by decide)) (exec_csrw_pmpaddr0 h r v hv c hc c0 c1) ?_
  rw [exec_csrw_pmpaddr0 (a.mach sub h) r v ((a.fixed sub _ (by decide)).trans hv) c
    ((a.fixed sub _ (by decide)).trans hc) c0 c1, a.x sub _ o]

theorem csrw_pmpaddr1_same (r : BitVec 5) (o : Rd E r.toFin) (v : Vector (BitVec 64) 64)
    (hv : u.regs.get? .pmpaddr_n = some v) (c : Vector (BitVec 8) 64)
    (hc : u.regs.get? .pmpcfg_n = some c) (c0 : c[1] = 0#8) (c1 : c[2] = 0#8) :
    Same (csrw 0x3b1#12 r) u u' := by
  refine writes a sub h _ (Write.insert .pmpaddr_n (vectorUpdate v 1 (pmpKeep (xval u.regs r.toFin)))
    (by decide)) (exec_csrw_pmpaddr1 h r v hv c hc c0 c1) ?_
  rw [exec_csrw_pmpaddr1 (a.mach sub h) r v ((a.fixed sub _ (by decide)).trans hv) c
    ((a.fixed sub _ (by decide)).trans hc) c0 c1, a.x sub _ o]

theorem csrw_pmpcfg0_same (r : BitVec 5) (o : Rd E r.toFin) (c : Vector (BitVec 8) 64)
    (hc : u.regs.get? .pmpcfg_n = some c) (free : ∀ i < 16, pmpLocked c[i]! = false)
    (hz : xval u.regs r.toFin = 0#64) : Same (csrw 0x3a0#12 r) u u' :=
  writes a sub h _ (Write.insert .pmpcfg_n (set8 c 0 0#8 0#8) (by decide))
    (exec_csrw_pmpcfg0 h r c hc free hz)
    (exec_csrw_pmpcfg0 (a.mach sub h) r c ((a.fixed sub _ (by decide)).trans hc) free
      ((a.x sub _ o).trans hz))

theorem csrw_pmpcfg0_on_same (r : BitVec 5) (o : Rd E r.toFin) (c : Vector (BitVec 8) 64)
    (hc : u.regs.get? .pmpcfg_n = some c) (free : ∀ i < 16, pmpLocked c[i]! = false)
    (hz : xval u.regs r.toFin = 0x0F00#64) : Same (csrw 0x3a0#12 r) u u' :=
  writes a sub h _ (Write.insert .pmpcfg_n (set8 c 0 0#8 15#8) (by decide))
    (exec_csrw_pmpcfg0_on h r c hc free hz)
    (exec_csrw_pmpcfg0_on (a.mach sub h) r c ((a.fixed sub _ (by decide)).trans hc) free
      ((a.x sub _ o).trans hz))

theorem csrw_pmpcfg2_same (r : BitVec 5) (o : Rd E r.toFin) (c : Vector (BitVec 8) 64)
    (hc : u.regs.get? .pmpcfg_n = some c) (free : ∀ i < 16, pmpLocked c[i]! = false)
    (hz : xval u.regs r.toFin = 0#64) : Same (csrw 0x3a2#12 r) u u' :=
  writes a sub h _ (Write.insert .pmpcfg_n (set8 c 8 0#8 0#8) (by decide))
    (exec_csrw_pmpcfg2 h r c hc free hz)
    (exec_csrw_pmpcfg2 (a.mach sub h) r c ((a.fixed sub _ (by decide)).trans hc) free
      ((a.x sub _ o).trans hz))

theorem csrw_mcause_same : Same (csrw 0x342#12 0#5) u u' :=
  writes a sub h _ (Write.insert .mcause 0#64 (by decide)) (exec_csrw_mcause h)
    (exec_csrw_mcause (a.mach sub h))

theorem csrw_mtval_same : Same (csrw 0x343#12 0#5) u u' :=
  writes a sub h _ (Write.insert .mtval 0#64 (by decide)) (exec_csrw_mtval h)
    (exec_csrw_mtval (a.mach sub h))

end ClockSteps
