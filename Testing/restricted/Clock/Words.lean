/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- One step of any word of the table, from two states that agree. `Ready E u i E'` lists what the
instruction needs of the state `u` (what Restricted's `exec_` lemma of its form asks), with the
registers that may differ before (`E`) and after (`E'`). -/
import Clock.Kinds2
import Clock.Table
import Restricted.KernelImage
import Restricted.Ready
import Link.Dec

namespace ClockSteps
open LeanRV64D LeanRV64D.Functions Sail Restricted Box
open Restricted.Kernel
open Proven (xregs xval xset)

set_option maxRecDepth 1000000

theorem ready_both {E E' : List Register} {u u' : St} {m i} (r : Ready E u m i E')
    (a : Agree E u u') (sub : E ⊆ loose) (h : Mach u m) : Both E' i u u' ∧ E' ⊆ loose := by
  have keep : ∀ {j : instruction}, Same j u u' → Both E j u u' ∧ E ⊆ loose :=
    fun s => ⟨s.both a, sub⟩
  have add : ∀ (x : Register), x ∈ loose → ∀ {F : List Register}, F ⊆ loose → x :: F ⊆ loose :=
    fun x hx F hF y hy => by
      rcases List.mem_cons.1 hy with e | e
      · exact e ▸ hx
      · exact hF e
  cases r with
  | lui i rd => exact keep (lui_same a sub h i rd)
  | auipc i rd pc hpc => exact keep (auipc_same a sub h i rd pc hpc)
  | addi i r1 rd o => exact keep (addi_same a sub h i r1 rd o)
  | andi i r1 rd o => exact keep (andi_same a sub h i r1 rd o)
  | add r2 r1 rd o1 o2 => exact keep (add_same a sub h r2 r1 rd o1 o2)
  | add_t1 r2 r1 t1 =>
    exact ⟨t1_both a t1 _ _ (exec_add h r2 r1 6#5) (exec_add (a.mach sub h) r2 r1 6#5), sub⟩
  | sub r2 r1 rd o1 o2 => exact keep (sub_same a sub h r2 r1 rd o1 o2)
  | or r2 r1 rd o1 o2 => exact keep (or_same a sub h r2 r1 rd o1 o2)
  | slli k r1 rd o => exact keep (slli_same a sub h k r1 rd o)
  | srli k r1 rd o => exact keep (srli_same a sub h k r1 rd o)
  | mul r2 r1 rd o1 o2 => exact keep (mul_same a sub h r2 r1 rd o1 o2)
  | sll r2 r1 rd o1 o2 => exact keep (sll_same a sub h r2 r1 rd o1 o2)
  | srl r2 r1 rd o1 o2 => exact keep (srl_same a sub h r2 r1 rd o1 o2)
  | addiw i r1 rd o => exact keep (addiw_same a sub h i r1 rd o)
  | jal i rd pc np hpc hnp al => exact keep (jal_same a sub h i rd pc np hpc hnp al)
  | jalr i rs1 rd to_ np ht o al hnp => exact keep (jalr_link_same a sub h i rs1 rd to_ np ht o al hnp)
  | branch i r2 r1 op pc hpc al o1 o2 => exact keep (branch_same a sub h i r2 r1 op pc hpc al o1 o2)
  | fencei i r1 rd => exact keep (fencei_same a sub h i r1 rd)
  | sfence v hv => exact keep (sfence_same a sub h v hv)
  | sd imm r2 r1 x hx d o1 o2 => exact keep (sd_same a sub h imm r2 r1 x hx d o1 o2)
  | sd_mtimecmp imm r2 r1 hx o pm old now menv =>
    have there : ∀ x : Register, (∃ v, u.regs.get? x = some v) → ∃ v, u'.regs.get? x = some v := by
      intro x ⟨v, e⟩
      have c : u'.regs.contains x = true := by
        refine a.regs.there x ?_
        rw [Std.ExtDHashMap.contains_eq_isSome_get?, e]; rfl
      rw [Std.ExtDHashMap.contains_eq_isSome_get?] at c
      exact Option.isSome_iff_exists.1 c
    exact ⟨sd_mtimecmp_both a sub h imm r2 r1 hx o pm old now (there _ old) (there _ now) menv,
      add _ (by decide) (add _ (by decide) sub)⟩
  | sb imm r2 r1 x hx d o1 o2 => exact keep (sb_same a sub h imm r2 r1 x hx d o1 o2)
  | sw_exit imm r2 r1 hx free o1 o2 => exact keep (sw_exit_same a sub h imm r2 r1 hx free o1 o2)
  | ld imm r1 rd x v hx d word o => exact keep (ld_same a sub h imm r1 rd x v hx d word o)
  | ld_mtime imm r1 hx o pm ht _ =>
    obtain ⟨t, ht⟩ := ht
    have c : u'.regs.contains .mtime = true := by
      refine a.regs.there .mtime ?_
      rw [Std.ExtDHashMap.contains_eq_isSome_get?, ht]; rfl
    rw [Std.ExtDHashMap.contains_eq_isSome_get?] at c
    obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.1 c
    exact ⟨ld_mtime_both a sub h imm r1 t t' hx o pm ht ht', add _ (by decide) sub⟩
  | lbu imm r1 rd x b hx d b0 o => exact keep (lbu_same a sub h imm r1 rd x b hx d b0 o)
  | csrr_mscratch rd v hv => exact keep (csrr_mscratch_same a sub h rd v hv)
  | csrr_mepc rd v hv => exact keep (csrr_mepc_same a sub h rd v hv)
  | csrr_mcause rd v hv => exact keep (csrr_mcause_same a sub h rd v hv)
  | csrr_mtval rd v hv => exact keep (csrr_mtval_same a sub h rd v hv)
  | csrr_mhartid rd v hv => exact keep (csrr_mhartid_same a sub h rd v hv)
  | csrr_pmpcfg rd csr hc off => exact keep (csrr_pmpcfg_same a sub h rd csr hc off)
  | swap v hv o => exact keep (swap_same a sub h v hv o)
  | cli mpp => exact keep (cli_same a sub h mpp)
  | csrw_mscratch r o => exact keep (csrw_mscratch_same a sub h r o)
  | csrw_mtvec r o hz old => exact keep (csrw_mtvec_same a sub h r o hz old)
  | csrw_mepc r o hz old => exact keep (csrw_mepc_same a sub h r o hz old)
  | csrw_medeleg r o hz old => exact keep (csrw_medeleg_same a sub h r o hz old)
  | csrw_mideleg r o hz old => exact keep (csrw_mideleg_same a sub h r o hz old)
  | csrw_satp r o hz old => exact keep (csrw_satp_same a sub h r o hz old)
  | csrw_pmpaddr0 r o v hv c hc c0 c1 => exact keep (csrw_pmpaddr0_same a sub h r o v hv c hc c0 c1)
  | csrw_pmpaddr1 r o v hv c hc c0 c1 => exact keep (csrw_pmpaddr1_same a sub h r o v hv c hc c0 c1)
  | csrw_pmpcfg0 r o c hc free hz => exact keep (csrw_pmpcfg0_same a sub h r o c hc free hz)
  | csrw_pmpcfg0_on r o c hc free hz => exact keep (csrw_pmpcfg0_on_same a sub h r o c hc free hz)
  | csrw_pmpcfg2 r o c hc free hz => exact keep (csrw_pmpcfg2_same a sub h r o c hc free hz)
  | csrw_mcounteren r o hz old => exact keep (csrw_mcounteren_same a sub h r o hz old)
  | csrw_mie r o hz old => exact keep (csrw_mie_same a sub h r o hz old)
  | csrw_mstatus r o hz => exact keep (csrw_mstatus_same a sub h r o hz)
  | csrw_senvcfg r o hz old menv => exact keep (csrw_senvcfg_same a sub h r o hz old menv)
  | csrw_menvcfg r o hz old => exact keep (csrw_menvcfg_same a sub h r o hz old)
  | csrw_mcause => exact keep (csrw_mcause_same a sub h)
  | csrw_mtval => exact keep (csrw_mtval_same a sub h)
  | mret sc e sv mpp he al menv senv lpe =>
    have := sc
    exact ⟨mret_both a sub h e mpp he al menv sv senv lpe, sub⟩

/-- one step of our code, whatever word: its decoding and `Ready` are given -/
theorem ready_step {E E' s s' m pc w i}
    (decode : ∀ u, Mach u m → ext_decode w u = .ok i u) (r : Ready E (next s pc) m i E')
    (a : Agree E s s') (sub : E ⊆ loose) (h : Mach s m) (code : Code s pc w)
    (hpc : s.regs.get? .PC = some pc) (plain : is_lpad_instruction i = false)
    (minstret : ∃ r, s.regs.get? .minstret = some r) :
    ∃ t t', try_step 0 false s = .ok false t ∧ try_step 0 false s' = .ok false t' ∧
      Agree E' t t' ∧ E' ⊆ loose := by
  obtain ⟨b, sub'⟩ := ready_both r (a.next pc) sub (mach_next h pc)
  obtain ⟨t, t', x, y, z⟩ := step_both a sub sub' h code hpc decode plain b minstret
  exact ⟨t, t', x, y, z, sub'⟩

/-- a word of the table -/
theorem word_step {E E' s s' m pc w i} (p : (w, i) ∈ table)
    (r : Ready E (next s pc) m i E') (a : Agree E s s') (sub : E ⊆ loose) (h : Mach s m)
    (code : Code s pc w) (hpc : s.regs.get? .PC = some pc)
    (plain : is_lpad_instruction i = false) (minstret : ∃ r, s.regs.get? .minstret = some r) :
    ∃ t t', try_step 0 false s = .ok false t ∧ try_step 0 false s' = .ok false t' ∧
      Agree E' t t' ∧ E' ⊆ loose :=
  ready_step (fun u hu => table_decodes _ p u m hu) r a sub h code hpc plain minstret

/-- a word of `decide`: nano's code runs with this `mstatus` -/
theorem decide_step {E E' s s' pc w} (p : w ∈ Link.decWords)
    (r : Ready E (next s pc) 0x0000000A00000000#64 (Link.decodeW w) E') (a : Agree E s s')
    (sub : E ⊆ loose) (h : Mach s 0x0000000A00000000#64) (code : Code s pc w)
    (hpc : s.regs.get? .PC = some pc) (plain : is_lpad_instruction (Link.decodeW w) = false)
    (minstret : ∃ r, s.regs.get? .minstret = some r) :
    ∃ t t', try_step 0 false s = .ok false t ∧ try_step 0 false s' = .ok false t' ∧
      Agree E' t t' ∧ E' ⊆ loose :=
  ready_step (Link.decodes w p) r a sub h code hpc plain minstret

/-! ## every word has a lemma

`Ready` has no constructor for other forms, and `minstret` has `step_minstret`. -/

def hasForm : instruction → Bool
  | .Make_instruction_U (.UTYPE _) => true
  | .Make_instruction_I (.ITYPE (_, _, _, op)) => op == .ADDI || op == .ANDI
  | .Make_instruction_R (.RTYPE (_, _, _, op)) => op == .ADD || op == .SUB || op == .OR || op == .SLL || op == .SRL
  | .Make_instruction_M (.MUL (_, _, _, op)) => op == ⟨.Low, .Signed, .Signed⟩
  | .Make_instruction_S (.SHIFTIOP (_, _, _, op)) => op == .SLLI || op == .SRLI
  | .Make_instruction_A (.ADDIW _) => true
  | .Make_instruction_J (.JAL _) => true
  | .Make_instruction_J (.JALR _) => true
  | .Make_instruction_B (.BTYPE _) => true
  | .Make_instruction_F (.FENCEI _) => true
  | .Make_instruction_S (.SFENCE_VMA (.Regidx a, .Regidx b)) => a == 0 && b == 0
  | .Make_instruction_S (.STORE (_, _, _, n)) => n == 8 || n == 4 || n == 1
  | .Make_instruction_L (.LOAD (_, _, _, un, n)) => (!un && n == 8) || (un && n == 1)
  | .Make_instruction_C (.CSRImm (c, i, .Regidx d, op)) => c == 0x300 && i == 8 && d == 0 && op == .CSRRC
  | .Make_instruction_C (.CSRReg (c, .Regidx r, .Regidx d, .CSRRS)) =>
      r == 0 && [0x340, 0x341, 0x342, 0x343, 0xF14, 0x3A0, 0x3A2].contains c.toNat && d.toNat < 32
  | .Make_instruction_C (.CSRReg (c, .Regidx r, .Regidx d, .CSRRW)) =>
      (c == 0x340 && r == 31 && d == 31) ||
      (d == 0 && [0x340, 0x305, 0x341, 0x302, 0x303, 0x180, 0x3B0, 0x3B1, 0x3A0, 0x3A2, 0x306, 0x304,
        0x300, 0x10a, 0x30a].contains c.toNat) ||
      (d == 0 && r == 0 && [0x342, 0x343, 0xB02].contains c.toNat)
  | .Make_instruction_M (.MRET _) => true
  | _ => false

theorem table_forms : table.all (fun p => hasForm p.2) = true := by decide
theorem decide_forms : Link.decWords.all (fun w => hasForm (Link.decodeW w)) = true := by decide +kernel

/-! ## the table is our code -/

/-- where the drivers start and the code after them that runs in Machine mode, as indexes into
`kernelText` (box.S follows `decide` and is 136 words) -/
def drivers : Nat := (at_decideEnd.toNat - 0x80000000) / 4 + 136
def after : Nat := kernelText.length - 4

/-- every word of the image up to `decide`, from its end to the drivers, and the last four, is in the
table -/
theorem table_is_image :
    (kernelText.take ((at_decide.toNat - 0x80000000) / 4) ++
      (kernelText.take drivers).drop ((at_decideEnd.toNat - 0x80000000) / 4) ++
      kernelText.drop after).all (fun w => (table.map Prod.fst).contains w) = true := by decide

/-- planted: with `decide`'s words the statement is false -/
theorem table_not_decide : kernelText.all (fun w => (table.map Prod.fst).contains w) = false := by decide

end ClockSteps
