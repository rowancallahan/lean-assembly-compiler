/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- What one instruction of our Machine-mode code needs of a state to give the same result from a
state whose clocks differ. `Ready E u m i E'`: at `u`, the instruction `i` is well defined (what the
`exec_` lemma of its form asks); the registers in `E` may differ before it, those in `E'` after.
Used by Clock/ (the moving-clock machine) and recorded by the proofs of the paths. -/
import Restricted.KernelOps
import Restricted.Flush
import Restricted.WayMret

namespace ClockSteps
open LeanRV64D LeanRV64D.Functions Sail Restricted
open Proven (xval)

/-- the registers that two states may differ in -/
def loose : List Register := [.mtime, .mcycle, .mip, .mtimecmp, .x6]

/-- register `j` reads the same: it is not t1, or t1 is not loose now -/
abbrev Rd (E : List Register) (j : Fin 32) : Prop := j ≠ 6 ∨ Register.x6 ∉ E

end ClockSteps

namespace Restricted

abbrev Bytes := Std.ExtHashMap Nat (BitVec 8)

/-- The 64-bit word `v` is at `a`. -/
def Word (m : Bytes) (a : Nat) (v : BitVec 64) : Prop :=
  ∀ i < 8, m[a + i]? = some (v.extractLsb' (8 * i) 8)

end Restricted

namespace ClockSteps
open LeanRV64D LeanRV64D.Functions Sail Restricted
open Proven (xval)

inductive Ready (E : List Register) (u : St) (m : BitVec 64) : instruction → List Register → Prop
  | lui (i rd) : Ready E u m (.Make_instruction_U (.UTYPE (i, reg rd, .LUI))) E
  | auipc (i rd pc) (hpc : u.regs.get? .PC = some pc) :
      Ready E u m (.Make_instruction_U (.UTYPE (i, reg rd, .AUIPC))) E
  | addi (i r1 rd) (o : Rd E r1.toFin) : Ready E u m (.Make_instruction_I (.ITYPE (i, reg r1, reg rd, .ADDI))) E
  | andi (i r1 rd) (o : Rd E r1.toFin) : Ready E u m (.Make_instruction_I (.ITYPE (i, reg r1, reg rd, .ANDI))) E
  | add (r2 r1 rd) (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
      Ready E u m (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .ADD))) E
  /-- box.S adds to the clock it has in t1: the two sums differ -/
  | add_t1 (r2 r1) (t1 : Register.x6 ∈ E) :
      Ready E u m (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg 6#5, .ADD))) E
  | sub (r2 r1 rd) (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
      Ready E u m (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .SUB))) E
  | or (r2 r1 rd) (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
      Ready E u m (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .OR))) E
  | slli (k r1 rd) (o : Rd E r1.toFin) : Ready E u m (.Make_instruction_S (.SHIFTIOP (k, reg r1, reg rd, .SLLI))) E
  | srli (k r1 rd) (o : Rd E r1.toFin) : Ready E u m (.Make_instruction_S (.SHIFTIOP (k, reg r1, reg rd, .SRLI))) E
  | mul (r2 r1 rd) (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
      Ready E u m (.Make_instruction_M (.MUL (reg r2, reg r1, reg rd, ⟨.Low, .Signed, .Signed⟩))) E
  | sll (r2 r1 rd) (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
      Ready E u m (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .SLL))) E
  | srl (r2 r1 rd) (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
      Ready E u m (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .SRL))) E
  | addiw (i r1 rd) (o : Rd E r1.toFin) : Ready E u m (.Make_instruction_A (.ADDIW (i, reg r1, reg rd))) E
  | jal (i rd pc np) (hpc : u.regs.get? .PC = some pc) (hnp : u.regs.get? .nextPC = some np)
      (al : (pc + sign_extend (m := 64) i).toNat % 4 = 0) :
      Ready E u m (.Make_instruction_J (.JAL (i, reg rd))) E
  | jalr (i rs1 rd to_ np) (ht : xval u.regs rs1.toFin + sign_extend (m := 64) i = to_) (o : Rd E rs1.toFin)
      (al : to_.toNat % 4 = 0) (hnp : u.regs.get? .nextPC = some np) :
      Ready E u m (.Make_instruction_J (.JALR (i, reg rs1, reg rd))) E
  | branch (i r2 r1 op pc) (hpc : u.regs.get? .PC = some pc)
      (al : (pc + sign_extend (m := 64) i).toNat % 4 = 0) (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
      Ready E u m (.Make_instruction_B (.BTYPE (i, reg r2, reg r1, op))) E
  | fencei (i r1 rd) : Ready E u m (.Make_instruction_F (.FENCEI (i, reg r1, reg rd))) E
  | sfence (v : Restricted.Tlb) (hv : u.regs.get? .tlb = some v) :
      Ready E u m (.Make_instruction_S (.SFENCE_VMA (reg 0#5, reg 0#5))) E
  | sd (imm r2 r1 x) (hx : xval u.regs r1.toFin + imm.signExtend 64 = x) (d : Data u x (.Store .Data))
      (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
      Ready E u m (.Make_instruction_S (.STORE (imm, reg r2, reg r1, 8))) E
  | sd_mtimecmp (imm r2 r1) (hx : xval u.regs r1.toFin + imm.signExtend 64 = 0x2004000#64)
      (o : Rd E r1.toFin) (pm : PmpFree u 0x2004000#64 8 (.Store .Data))
      (old : ∃ v, u.regs.get? .mtimecmp = some v) (now : ∃ v, u.regs.get? .mtime = some v)
      (menv : u.regs.get? .menvcfg = some 0#64) :
      Ready E u m (.Make_instruction_S (.STORE (imm, reg r2, reg r1, 8))) (.mtimecmp :: .mip :: E)
  | sb (imm r2 r1 x) (hx : xval u.regs r1.toFin + imm.signExtend 64 = x) (d : Byte1 u x (.Store .Data))
      (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
      Ready E u m (.Make_instruction_S (.STORE (imm, reg r2, reg r1, 1))) E
  | sw_exit (imm r2 r1) (hx : xval u.regs r1.toFin + imm.signExtend 64 = 0x100000#64)
      (free : PmpFree u 0x100000#64 4 (.Store .Data)) (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
      Ready E u m (.Make_instruction_S (.STORE (imm, reg r2, reg r1, 4))) E
  | ld (imm r1 rd x v) (hx : xval u.regs r1.toFin + imm.signExtend 64 = x) (d : Data u x (.Load .Data))
      (word : Word u.mem x.toNat v) (o : Rd E r1.toFin) :
      Ready E u m (.Make_instruction_L (.LOAD (imm, reg r1, reg rd, false, 8))) E
  /-- box.S reads the clock into t1 -/
  | ld_mtime (imm r1) (hx : xval u.regs r1.toFin + imm.signExtend 64 = 0x200BFF8#64) (o : Rd E r1.toFin)
      (pm : PmpFree u 0x200BFF8#64 8 (.Load .Data)) (ht : ∃ t, u.regs.get? .mtime = some t)
      /- through t0: the reload of t1 at box.S's word 51 is not this -/
      (t0 : r1 = 5#5) :
      Ready E u m (.Make_instruction_L (.LOAD (imm, reg r1, reg 6#5, false, 8))) (.x6 :: E)
  | lbu (imm r1 rd x b) (hx : xval u.regs r1.toFin + imm.signExtend 64 = x) (d : Byte1 u x (.Load .Data))
      (b0 : u.mem[x.toNat]? = some b) (o : Rd E r1.toFin) :
      Ready E u m (.Make_instruction_L (.LOAD (imm, reg r1, reg rd, true, 1))) E
  | csrr_mscratch (rd v) (hv : u.regs.get? .mscratch = some v) :
      Ready E u m (.Make_instruction_C (.CSRReg (0x340#12, reg 0#5, reg rd, .CSRRS))) E
  | csrr_mepc (rd v) (hv : u.regs.get? .mepc = some v) :
      Ready E u m (.Make_instruction_C (.CSRReg (0x341#12, reg 0#5, reg rd, .CSRRS))) E
  | csrr_mcause (rd v) (hv : u.regs.get? .mcause = some v) :
      Ready E u m (.Make_instruction_C (.CSRReg (0x342#12, reg 0#5, reg rd, .CSRRS))) E
  | csrr_mtval (rd v) (hv : u.regs.get? .mtval = some v) :
      Ready E u m (.Make_instruction_C (.CSRReg (0x343#12, reg 0#5, reg rd, .CSRRS))) E
  | csrr_mhartid (rd v) (hv : u.regs.get? .mhartid = some v) :
      Ready E u m (.Make_instruction_C (.CSRReg (0xF14#12, reg 0#5, reg rd, .CSRRS))) E
  | csrr_pmpcfg (rd csr) (hc : csr = 0x3A0#12 ∨ csr = 0x3A2#12)
      (off : u.regs.get? .pmpcfg_n = some (Vector.replicate 64 0#8)) :
      Ready E u m (.Make_instruction_C (.CSRReg (csr, reg 0#5, reg rd, .CSRRS))) E
  | swap (v) (hv : u.regs.get? .mscratch = some v) (o : Rd E 31) :
      Ready E u m (.Make_instruction_C (.CSRReg (0x340#12, reg 31#5, reg 31#5, .CSRRW))) E
  | cli (mpp : _get_Mstatus_MPP (m &&& 18446744073709551607#64) ≠ 2#2) :
      Ready E u m (.Make_instruction_C (.CSRImm (0x300#12, 8#5, reg 0#5, .CSRRC))) E
  | csrw_mscratch (r) (o : Rd E r.toFin) : Ready E u m (csrw 0x340#12 r) E
  | csrw_mtvec (r) (o : Rd E r.toFin) (hz : _get_Mtvec_Mode (Mk_Mtvec (xval u.regs r.toFin)) = 0#2)
      (old : ∃ v, u.regs.get? .mtvec = some v) : Ready E u m (csrw 0x305#12 r) E
  | csrw_mepc (r) (o : Rd E r.toFin) (hz : (xval u.regs r.toFin).toNat % 2 = 0)
      (old : ∃ v, u.regs.get? .mepc = some v) : Ready E u m (csrw 0x341#12 r) E
  | csrw_medeleg (r) (o : Rd E r.toFin) (hz : xval u.regs r.toFin = 0#64)
      (old : ∃ v, u.regs.get? .medeleg = some v) : Ready E u m (csrw 0x302#12 r) E
  | csrw_mideleg (r) (o : Rd E r.toFin) (hz : xval u.regs r.toFin = 0#64)
      (old : ∃ v, u.regs.get? .mideleg = some v) : Ready E u m (csrw 0x303#12 r) E
  | csrw_satp (r) (o : Rd E r.toFin) (hz : xval u.regs r.toFin = 0#64)
      (old : ∃ v, u.regs.get? .satp = some v) : Ready E u m (csrw 0x180#12 r) E
  | csrw_pmpaddr0 (r) (o : Rd E r.toFin) (v : Vector (BitVec 64) 64) (hv : u.regs.get? .pmpaddr_n = some v)
      (c : Vector (BitVec 8) 64) (hc : u.regs.get? .pmpcfg_n = some c) (c0 : c[0] = 0#8) (c1 : c[1] = 0#8) :
      Ready E u m (csrw 0x3b0#12 r) E
  | csrw_pmpaddr1 (r) (o : Rd E r.toFin) (v : Vector (BitVec 64) 64) (hv : u.regs.get? .pmpaddr_n = some v)
      (c : Vector (BitVec 8) 64) (hc : u.regs.get? .pmpcfg_n = some c) (c0 : c[1] = 0#8) (c1 : c[2] = 0#8) :
      Ready E u m (csrw 0x3b1#12 r) E
  | csrw_pmpcfg0 (r) (o : Rd E r.toFin) (c : Vector (BitVec 8) 64) (hc : u.regs.get? .pmpcfg_n = some c)
      (free : ∀ i < 16, pmpLocked c[i]! = false) (hz : xval u.regs r.toFin = 0#64) :
      Ready E u m (csrw 0x3a0#12 r) E
  | csrw_pmpcfg0_on (r) (o : Rd E r.toFin) (c : Vector (BitVec 8) 64) (hc : u.regs.get? .pmpcfg_n = some c)
      (free : ∀ i < 16, pmpLocked c[i]! = false) (hz : xval u.regs r.toFin = 0x0F00#64) :
      Ready E u m (csrw 0x3a0#12 r) E
  | csrw_pmpcfg2 (r) (o : Rd E r.toFin) (c : Vector (BitVec 8) 64) (hc : u.regs.get? .pmpcfg_n = some c)
      (free : ∀ i < 16, pmpLocked c[i]! = false) (hz : xval u.regs r.toFin = 0#64) :
      Ready E u m (csrw 0x3a2#12 r) E
  | csrw_mcounteren (r) (o : Rd E r.toFin) (hz : xval u.regs r.toFin = 0#64)
      (old : ∃ v, u.regs.get? .mcounteren = some v) : Ready E u m (csrw 0x306#12 r) E
  | csrw_mie (r) (o : Rd E r.toFin) (hz : xval u.regs r.toFin = 128#64)
      (old : ∃ v, u.regs.get? .mie = some v) : Ready E u m (csrw 0x304#12 r) E
  | csrw_mstatus (r) (o : Rd E r.toFin) (hz : xval u.regs r.toFin = 0#64) : Ready E u m (csrw 0x300#12 r) E
  | csrw_senvcfg (r) (o : Rd E r.toFin) (hz : xval u.regs r.toFin = 0#64)
      (old : ∃ v, u.regs.get? .senvcfg = some v) (menv : ∃ v, u.regs.get? .menvcfg = some v) :
      Ready E u m (csrw 0x10a#12 r) E
  | csrw_menvcfg (r) (o : Rd E r.toFin) (hz : xval u.regs r.toFin = 0#64)
      (old : ∃ o, u.regs.get? .menvcfg = some o ∧ o &&& menvWpri = 0#64) :
      Ready E u m (csrw 0x30a#12 r) E
  | csrw_mcause : Ready E u m (csrw 0x342#12 0#5) E
  | csrw_mtval : Ready E u m (csrw 0x343#12 0#5) E
  | mret (sc : SilentCancel) (e sv) (mpp : _get_Mstatus_MPP m = 0#2) (he : u.regs.get? .mepc = some e) (al : e.toNat % 2 = 0)
      (menv : u.regs.get? .menvcfg = some 0#64) (senv : u.regs.get? .senvcfg = some sv)
      (lpe : _get_SEnvcfg_LPE sv = 0#1) : Ready E u m (.Make_instruction_M (.MRET ())) E

/-- `Ready` for `i` at `u`, whichever clock registers are apart (t1 not among them) -/
def Fine (i : instruction) (u : St) (m : BitVec 64) : Prop :=
  ∀ E : List Register, E ⊆ loose → Register.x6 ∉ E → ∃ E', Ready E u m i E'

/-- what a step of our code at `s` needs: the word at the pc, its decoding, and `Ready` with any
clock registers apart (t1 not among them) -/
def Known (s : St) : Prop :=
  ∃ pc w i m, s.regs.get? .PC = some pc ∧ Mach s m ∧ Code s pc w ∧
    (∀ u, Mach u m → ext_decode w u = .ok i u) ∧ is_lpad_instruction i = false ∧
    ((∀ E : List Register, E ⊆ loose → Register.x6 ∉ E →
        ∃ E', Ready E (next s pc) m i E' ∧ Register.x6 ∉ E') ∨
      /- `csrw minstret, zero`: its step is not like the others (Clock/Kinds2.step_minstret) -/
      i = csrw 0xB02#12 0#5)

end ClockSteps
