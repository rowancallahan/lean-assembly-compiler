/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- A step of `decide` (`Classes.pick`) is also a step from the states with other clocks. The
instruction's needs (`ClockSteps.Ready`) are the accesses `Acc` of the word. -/
import Link.Classes
import Clock.Words

namespace Link
open LeanRV64D LeanRV64D.Functions Sail Restricted Box
open Proven (xval xset)
open ClockSteps (Ready Rd Agree)

set_option maxRecDepth 1000000

theorem ready_of (s : St) (w : BitVec 32) (pc : BitVec 64) (c : Conf s) (hw : w ∈ decWords)
    (here : s.regs.get? .PC = some pc) (al : pc.toNat % 4 = 0) (acc : Acc s w)
    (E : List Register) (t1 : Register.x6 ∉ E) :
    Ready E (next s pc) 0x0000000A00000000#64 (decodeW w) E := by
  have sh := shapes w hw
  unfold shape at sh
  rw [Bool.and_eq_true, beq_iff_eq] at sh
  obtain ⟨-, sh⟩ := sh
  have x := next_val s pc
  have rd : ∀ j : Fin 32, Rd E j := fun _ => .inr t1
  by_cases h13 : op w = 0x13#7
  · rw [if_pos h13] at sh
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at sh
    unfold op at h13
    rcases sh with (⟨h3, -⟩ | ⟨h3, -⟩) | ⟨h3, -⟩ <;> unfold f3 at h3
    · rw [show decodeW w = .Make_instruction_I (.ITYPE (immI w, rs1F w, rdF w, .ADDI)) by
        simp [decodeW, h13, h3]]
      exact .addi _ _ _ (rd _)
    · rw [show decodeW w = .Make_instruction_S (.SHIFTIOP (w.extractLsb' 20 6, rs1F w, rdF w, .SLLI)) by
        simp [decodeW, h13, h3]]
      exact .slli _ _ _ (rd _)
    · rw [show decodeW w = .Make_instruction_S (.SHIFTIOP (w.extractLsb' 20 6, rs1F w, rdF w, .SRLI)) by
        simp [decodeW, h13, h3]]
      exact .srli _ _ _ (rd _)
  rw [if_neg h13] at sh
  by_cases h33 : op w = 0x33#7
  · rw [if_pos h33] at sh
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at sh
    unfold op at h33
    rcases sh with (((⟨h7, -⟩ | ⟨⟨⟨h7, h3⟩, -⟩, -⟩) | ⟨h7, -⟩) | ⟨⟨h7, h3⟩, -⟩) | ⟨⟨h7, h3⟩, -⟩ <;>
      unfold f7 at h7
    · rw [show decodeW w = .Make_instruction_M (.MUL (rs2F w, rs1F w, rdF w, ⟨.Low, .Signed, .Signed⟩)) by
        simp [decodeW, h33, h7]]
      exact .mul _ _ _ (rd _) (rd _)
    · unfold f3 at h3
      rw [show decodeW w = .Make_instruction_R (.RTYPE (rs2F w, rs1F w, rdF w, .ADD)) by
        simp [decodeW, h33, h7, h3]]
      exact .add _ _ _ (rd _) (rd _)
    · rw [show decodeW w = .Make_instruction_R (.RTYPE (rs2F w, rs1F w, rdF w, .SUB)) by
        simp [decodeW, h33, h7]]
      exact .sub _ _ _ (rd _) (rd _)
    · unfold f3 at h3
      rw [show decodeW w = .Make_instruction_R (.RTYPE (rs2F w, rs1F w, rdF w, .SLL)) by
        simp [decodeW, h33, h7, h3]]
      exact .sll _ _ _ (rd _) (rd _)
    · unfold f3 at h3
      rw [show decodeW w = .Make_instruction_R (.RTYPE (rs2F w, rs1F w, rdF w, .SRL)) by
        simp [decodeW, h33, h7, h3]]
      exact .srl _ _ _ (rd _) (rd _)
  rw [if_neg h33] at sh
  by_cases h23 : op w = 0x23#7
  · rw [if_pos h23] at sh
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at sh
    have a := acc.st h23
    unfold op at h23
    rcases sh with ⟨h3, -⟩ | ⟨h3, -⟩
    · rw [if_pos h3] at a; unfold f3 at h3
      rw [show decodeW w = .Make_instruction_S (.STORE (immS w, rs2F w, rs1F w, 1)) by
        simp [decodeW, h23, h3]]
      exact .sb _ _ _ (xval s.regs (rs1N w) + (immS w).signExtend 64) (by rw [x]; rfl)
        ⟨a.low, a.top, next_data (c := c) _ _ _ _ (by decide)⟩ (rd _) (rd _)
    · rw [if_neg (by rw [h3]; decide)] at a; unfold f3 at h3
      rw [show decodeW w = .Make_instruction_S (.STORE (immS w, rs2F w, rs1F w, 8)) by
        simp [decodeW, h23, h3]]
      exact .sd _ _ _ (xval s.regs (rs1N w) + (immS w).signExtend 64) (by rw [x]; rfl)
        ⟨a.al, a.low, a.top, next_data (c := c) _ _ _ _ (by decide)⟩ (rd _) (rd _)
  rw [if_neg h23] at sh
  by_cases h03 : op w = 0x03#7
  · rw [if_pos h03] at sh
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at sh
    have a := acc.ld h03
    unfold op at h03
    have byte : ∀ k : Nat, (s.mem[k]?).isSome = true → ∃ b, s.mem[k]? = some b := fun _ h =>
      Option.isSome_iff_exists.1 h
    rcases sh with ⟨h3, -⟩ | ⟨h3, -⟩
    · rw [if_pos h3] at a; unfold f3 at h3
      rw [show decodeW w = .Make_instruction_L (.LOAD (immI w, rs1F w, rdF w, false, 8)) by
        simp [decodeW, h03, h3]]
      generalize hA : xval s.regs (rs1N w) + (immI w).signExtend 64 = A at a
      obtain ⟨b0, h0⟩ := byte _ (a.there 0 (by decide))
      obtain ⟨b1, h1⟩ := byte _ (a.there 1 (by decide))
      obtain ⟨b2, h2⟩ := byte _ (a.there 2 (by decide))
      obtain ⟨b3, h3'⟩ := byte _ (a.there 3 (by decide))
      obtain ⟨b4, h4⟩ := byte _ (a.there 4 (by decide))
      obtain ⟨b5, h5⟩ := byte _ (a.there 5 (by decide))
      obtain ⟨b6, h6⟩ := byte _ (a.there 6 (by decide))
      obtain ⟨b7, h7⟩ := byte _ (a.there 7 (by decide))
      rw [Nat.add_zero] at h0
      refine .ld _ _ _ A (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) (by rw [x]; exact hA)
        ⟨a.al, a.low, a.top, next_data (c := c) _ _ _ _ (by decide)⟩ (fun i hi => ?_) (rd _)
      obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := cat8 b0 b1 b2 b3 b4 b5 b6 b7
      show s.mem[A.toNat + i]? = _
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0.trans (congrArg some c0.symm)
      · exact h1.trans (congrArg some c1.symm)
      · exact h2.trans (congrArg some c2.symm)
      · exact h3'.trans (congrArg some c3.symm)
      · exact h4.trans (congrArg some c4.symm)
      · exact h5.trans (congrArg some c5.symm)
      · exact h6.trans (congrArg some c6.symm)
      · exact h7.trans (congrArg some c7.symm)
    · rw [if_neg (by rw [h3]; decide)] at a; unfold f3 at h3
      rw [show decodeW w = .Make_instruction_L (.LOAD (immI w, rs1F w, rdF w, true, 1)) by
        simp [decodeW, h03, h3]]
      generalize hA : xval s.regs (rs1N w) + (immI w).signExtend 64 = A at a
      obtain ⟨b0, h0⟩ := byte _ (a.there 0 (by decide))
      rw [Nat.add_zero] at h0
      exact .lbu _ _ _ A b0 (by rw [x]; exact hA) ⟨a.low, a.top, next_data (c := c) _ _ _ _ (by decide)⟩
        h0 (rd _)
  rw [if_neg h03] at sh
  have target : ∀ imm : BitVec 64, imm.toNat % 4 = 0 → (pc + imm).toNat % 4 = 0 :=
    fun imm h => aligned_add pc _ al h
  by_cases h63 : op w = 0x63#7
  · rw [if_pos h63] at sh
    simp only [Bool.and_eq_true, beq_iff_eq] at sh
    obtain ⟨⟨al4, -⟩, -⟩ := sh
    unfold op at h63
    rw [show decodeW w = .Make_instruction_B (.BTYPE (immB w, rs2F w, rs1F w, branchOp (f3 w))) by
      simp [decodeW, h63, f3]]
    exact .branch _ _ _ _ pc (next_pc s pc pc here)
      (target _ (show (BitVec.signExtend 64 _).toNat % 4 = 0 by rw [sext_mod4 _ (by decide)]; exact al4)) (rd _) (rd _)
  rw [if_neg h63] at sh
  by_cases h6f : op w = 0x6f#7
  · rw [if_pos h6f] at sh
    simp only [Bool.and_eq_true, beq_iff_eq] at sh
    obtain ⟨al4, -⟩ := sh
    unfold op at h6f
    rw [show decodeW w = .Make_instruction_J (.JAL (immJ w, rdF w)) by simp [decodeW, h6f]]
    exact .jal _ _ pc _ (next_pc s pc pc here) (Restricted.Kernel.next_npc s pc)
      (target _ (show (BitVec.signExtend 64 _).toNat % 4 = 0 by rw [sext_mod4 _ (by decide)]; exact al4))
  rw [if_neg h6f] at sh
  by_cases h67 : op w = 0x67#7
  · rw [if_pos h67] at sh
    have a4 := acc.jr h67
    unfold op at h67
    rw [show decodeW w = .Make_instruction_J (.JALR (immI w, rs1F w, rdF w)) by simp [decodeW, h67]]
    exact .jalr _ _ _ (xval s.regs (rs1N w) + (immI w).signExtend 64) _ (by rw [x]; rfl) (rd _) a4
      (Restricted.Kernel.next_npc s pc)
  rw [if_neg h67] at sh
  exact absurd sh (by decide)

theorem moving_sub : moving ⊆ ClockSteps.loose := by
  intro r h
  simp only [moving, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem known_of (s : St) (w : BitVec 32) (pc : BitVec 64) (c : Conf s) (hw : w ∈ decWords)
    (here : s.regs.get? .PC = some pc) (al : pc.toNat % 4 = 0) (lo : 0x80000000 ≤ pc.toNat)
    (hi : pc.toNat + 4 ≤ 0x100000000) (bytes : Proven.instrAt s pc w) (acc : Acc s w) : Known s := by
  intro u a
  have sh := shapes w hw
  unfold shape at sh
  rw [Bool.and_eq_true, beq_iff_eq] at sh
  have code : Code s pc w :=
    ⟨al, lo, hi, bytes.1, bytes.2.1, bytes.2.2.1, bytes.2.2.2, free s c _ _ _ (by decide), sh.1⟩
  have fixed : ∀ r : Register, r ∉ moving → u.regs.get? r = s.regs.get? r := a.regs.same
  have pc' : u.regs.get? .PC = some pc := (fixed _ (by decide)).trans here
  have cu : Conf u :=
    { mach := a.mach moving_sub c.mach
      off := (fixed _ (by decide)).trans c.off
      pa := c.pa.imp fun _ e => (fixed _ (by decide)).trans e
      pc := ⟨pc, pc'⟩ }
  have x : ∀ j, xval u.regs j = xval s.regs j := fun j => a.x moving_sub j (.inr (by decide))
  have au : Acc u w :=
    { ld := fun h => by
        have r := acc.ld h
        rw [x]
        exact ⟨r.al, r.low, r.top, fun k hk => a.mem ▸ r.there k hk⟩
      st := fun h => by rw [x]; exact acc.st h
      jr := fun h => by rw [x]; exact acc.jr h }
  exact ⟨pc, w, pc', hw, a.code moving_sub code, fun E t1 => ready_of u w pc cu hw pc' al au E t1⟩

theorem moves_of (s t : St) (w : BitVec 32) (pc : BitVec 64) (c : Conf s) (hw : w ∈ decWords)
    (here : s.regs.get? .PC = some pc) (al : pc.toNat % 4 = 0) (lo : 0x80000000 ≤ pc.toNat)
    (hi : pc.toNat + 4 ≤ 0x100000000) (bytes : Proven.instrAt s pc w) (acc : Acc s w)
    (step : ∀ n w', try_step n w' s = .ok false t) : Moves s t := by
  intro u a
  have sh := shapes w hw
  unfold shape at sh
  rw [Bool.and_eq_true, beq_iff_eq] at sh
  have plain : is_lpad_instruction (decodeW w) = false := by
    unfold decodeW
    simp only
    repeat' split
    all_goals rfl
  have code : Code s pc w :=
    ⟨al, lo, hi, bytes.1, bytes.2.1, bytes.2.2.1, bytes.2.2.2, free s c _ _ _ (by decide), sh.1⟩
  have sub := moving_sub
  obtain ⟨t0, u', s1, s2, after, -⟩ := ClockSteps.decide_step hw (ready_of s w pc c hw here al acc moving (by decide)) a sub
    c.mach code here plain c.mach.minstret
  have e : t0 = t := by
    have := s1.symm.trans (step 0 false)
    injection this
  subst e
  exact ⟨u', fun n w' => (step_args u (a.mach sub c.mach) n w').trans s2, after⟩

end Link
