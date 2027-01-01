/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- Every word of `decide`: the step that nano's lemma takes on the low state and the step on the
kernel's state do the same. -/
import Link.Step
import Link.Shapes
import Link.Exec

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Link
open LeanRV64D LeanRV64D.Functions Sail Restricted Proven.Top
open Proven (xregs xval xset getX Next Retires CfgFor storeBytes le8)
open Proven.G
open Proven (wB wJ)

/-- what an access needs of the address: aligned, in RAM; for a load the bytes are there -/
structure Reads (s : St) (a : BitVec 64) (n : Nat) : Prop where
  al : a.toNat % n = 0
  low : 0x80000000 ≤ a.toNat
  top : a.toNat + n ≤ 0x100000000
  there : ∀ k < n, (s.mem[a.toNat + k]?).isSome = true

structure Writes (a : BitVec 64) (n : Nat) : Prop where
  al : a.toNat % n = 0
  low : 0x80000000 ≤ a.toNat
  top : a.toNat + n ≤ 0x100000000

/-- what the word may ask of the registers -/
structure Acc (s : St) (w : BitVec 32) : Prop where
  ld : op w = 0x03#7 → Reads s (xval s.regs (rs1N w) + (immI w).signExtend 64)
    (if f3 w = 3#3 then 8 else 1)
  st : op w = 0x23#7 → Writes (xval s.regs (rs1N w) + (immS w).signExtend 64)
    (if f3 w = 0#3 then 1 else 8)
  jr : op w = 0x67#7 → (xval s.regs (rs1N w) + (immI w).signExtend 64).toNat % 4 = 0

theorem keepsBytes (m : Restricted.Bytes) (a : Nat) (b : BitVec 8) (k : Nat)
    (h : (m[k]?).isSome = true) : ((m.insert a b)[k]?).isSome = true := by
  rw [Std.ExtHashMap.getElem?_insert]; split
  · rfl
  · exact h

theorem storeKeeps (l : List (BitVec 8)) (m : Restricted.Bytes) (a k : Nat)
    (h : (m[k]?).isSome = true) : ((storeBytes m a l)[k]?).isSome = true := by
  induction l generalizing m a with
  | nil => exact h
  | cons b l ih => exact ih _ _ (keepsBytes m a b k h)

theorem nextPC_same (s : St) (pc : BitVec 64) :
    (next s pc).regs.insert .nextPC (BitVec.addInt pc 4) = (next s pc).regs := by
  show (((s.regs.insert .minstret_increment true).insert .nextPC (BitVec.addInt pc 4)).insert
    .nextPC (BitVec.addInt pc 4)) = _
  exact Proven.insert_insert_same

theorem eff_reg (s : St) (pc : BitVec 64) (rd : Fin 32) (v : BitVec 64) (mem : Restricted.Bytes) :
    eff s pc (BitVec.addInt pc 4) rd v mem = { next s pc with regs := xset (next s pc).regs rd v, mem := mem } := by
  unfold eff; rw [nextPC_same]

theorem add4 (pc : BitVec 64) : BitVec.addInt pc 4 = pc + 4 := rfl

theorem mach_of {s : St} (c : Conf s) (pc : BitVec 64) : Mach (next s pc) 0x0000000A00000000#64 :=
  Restricted.Kernel.mach_next c.mach pc

theorem next_pc (s : St) (pc q : BitVec 64) (h : s.regs.get? .PC = some q) :
    (next s pc).regs.get? .PC = some q := by
  show ((s.regs.insert .minstret_increment true).insert .nextPC _).get? .PC = _
  rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]; exact h

theorem next_mem (s : St) (pc : BitVec 64) : (next s pc).mem = s.mem := rfl

theorem next_val (s : St) (pc : BitVec 64) (j : BitVec 5) :
    xval (next s pc).regs j.toFin = xval s.regs (fin j) := Restricted.Kernel.next_x s pc _

theorem next_data {s : St} {c : Conf s} (pc a : BitVec 64) (n : Nat)
    (acc : MemoryAccessType mem_payload) (hn : n < 2 ^ 64) : PmpFree (next s pc) a n acc := by
  intro t h1 h2
  refine free s c a n acc hn t (h1.trans ?_) (h2.trans ?_) <;>
    (show ((s.regs.insert .minstret_increment true).insert .nextPC _).get? _ = _
     rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)])

theorem pick (s : St) (w : BitVec 32) (pc : BitVec 64) (c : Conf s) (hw : w ∈ decWords)
    (here : s.regs.get? .PC = some pc) (al : pc.toNat % 4 = 0) (lo : 0x80000000 ≤ pc.toNat)
    (hi : pc.toNat + 4 ≤ 0x100000000) (bytes : Proven.instrAt s pc w) (acc : Acc s w) :
    ∃ t u npc rd v mem, Did s t npc rd v mem ∧ Next (F := MisaOk) (low s) u npc rd v mem := by
  have sh := shapes w hw
  unfold shape at sh
  rw [Bool.and_eq_true, beq_iff_eq] at sh
  obtain ⟨long, sh⟩ := sh
  have plain : is_lpad_instruction (decodeW w) = false := by
    unfold decodeW
    simp only
    repeat' split
    all_goals rfl
  have ins : Ins s pc w (decodeW w) :=
    ⟨here, al, lo, hi, bytes, long, decodes w hw, plain⟩
  have cfg := cfg_low c
  have hpc : (low s).regs.get? .PC = some pc := (low_pc s).trans here
  have ok : Proven.pcOK pc := ⟨al, lo, hi⟩
  have bi : Proven.instrAt (low s) pc w := bytes
  have gx : ∀ j, getX (low s) j = xval s.regs j := low_x s
  have m := mach_of c pc
  have x := next_val s pc
  have same : ∀ k : Nat, (s.mem[k]?).isSome = true → (s.mem[k]?).isSome = true := fun _ h => h
  -- one register is written, the memory stays
  have reg : ∀ (rd : Fin 32) (v : BitVec 64),
      execute (decodeW w) (next s pc) = .ok (.Retire_Success ())
        { next s pc with regs := xset (next s pc).regs rd v } →
      (∃ u, Next (F := MisaOk) (low s) u (pc + 4) rd v s.mem) →
      ∃ t u npc rd v mem, Did s t npc rd v mem ∧ Next (F := MisaOk) (low s) u npc rd v mem := by
    intro rd v ex ⟨u, nx⟩
    obtain ⟨t, d⟩ := did c ins (BitVec.addInt pc 4) rd v s.mem
      (by rw [eff_reg]; exact ex) same
    exact ⟨t, u, _, _, _, _, d, nx⟩
  by_cases h13 : op w = 0x13#7
  · rw [if_pos h13] at sh
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at sh
    unfold op at h13
    rcases sh with (⟨h3, e⟩ | ⟨h3, e⟩) | ⟨h3, e⟩ <;> unfold f3 at h3
    · have d : decodeW w = .Make_instruction_I (.ITYPE (immI w, rs1F w, rdF w, .ADDI)) := by
        simp [decodeW, h13, h3]
      refine reg (rdN w) (xval s.regs (rs1N w) + (immI w).signExtend 64) ?_ ?_
      · rw [d]; unfold rs1F rdF
        have := exec_addi m (immI w) (w.extractLsb' 15 5) (w.extractLsb' 7 5)
        rw [x] at this; exact this
      · rw [← gx]; exact step_addi cfg hpc ok _ _ _ (e ▸ bi)
    · have d : decodeW w = .Make_instruction_S (.SHIFTIOP (w.extractLsb' 20 6, rs1F w, rdF w, .SLLI)) := by
        simp [decodeW, h13, h3]
      refine reg (rdN w) (xval s.regs (rs1N w) <<< (w.extractLsb' 20 6).toNat) ?_ ?_
      · rw [d]; unfold rs1F rdF
        have := exec_slli m (w.extractLsb' 20 6) (w.extractLsb' 15 5) (w.extractLsb' 7 5)
        rw [x] at this; exact this
      · rw [← gx]; exact step_slli cfg hpc ok _ _ _ (e ▸ bi)
    · have d : decodeW w = .Make_instruction_S (.SHIFTIOP (w.extractLsb' 20 6, rs1F w, rdF w, .SRLI)) := by
        simp [decodeW, h13, h3]
      refine reg (rdN w) (xval s.regs (rs1N w) >>> (w.extractLsb' 20 6).toNat) ?_ ?_
      · rw [d]; unfold rs1F rdF
        have := exec_srli m (w.extractLsb' 20 6) (w.extractLsb' 15 5) (w.extractLsb' 7 5)
        rw [x] at this; exact this
      · rw [← gx]; exact step_srli cfg hpc ok _ _ _ (e ▸ bi)
  rw [if_neg h13] at sh
  by_cases h33 : op w = 0x33#7
  · rw [if_pos h33] at sh
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at sh
    unfold op at h33
    rcases sh with (((⟨h7, e⟩ | ⟨⟨⟨h7, h3⟩, nz⟩, e⟩) | ⟨h7, e⟩) | ⟨⟨h7, h3⟩, e⟩) | ⟨⟨h7, h3⟩, e⟩ <;>
      unfold f7 at h7
    · have d : decodeW w = .Make_instruction_M (.MUL (rs2F w, rs1F w, rdF w, ⟨.Low, .Signed, .Signed⟩)) := by
        simp [decodeW, h33, h7]
      refine reg (rdN w) (xval s.regs (rs1N w) * xval s.regs (rs2N w)) ?_ ?_
      · rw [d]; unfold rs1F rs2F rdF
        have := exec_mul m (w.extractLsb' 20 5) (w.extractLsb' 15 5) (w.extractLsb' 7 5)
        rw [x, x] at this; exact this
      · rw [← gx, ← gx]; exact step_mul cfg hpc ok _ _ _ (e ▸ bi)
    · unfold f3 at h3
      have d : decodeW w = .Make_instruction_R (.RTYPE (rs2F w, rs1F w, rdF w, .ADD)) := by
        simp [decodeW, h33, h7, h3]
      refine reg (rdN w) (xval s.regs (rs1N w) + xval s.regs (rs2N w)) ?_ ?_
      · rw [d]; unfold rs1F rs2F rdF
        have := exec_add m (w.extractLsb' 20 5) (w.extractLsb' 15 5) (w.extractLsb' 7 5)
        rw [x, x] at this; exact this
      · rw [← gx, ← gx]; exact step_add cfg hpc ok _ _ _ nz (e ▸ bi)
    · have d : decodeW w = .Make_instruction_R (.RTYPE (rs2F w, rs1F w, rdF w, .SUB)) := by
        simp [decodeW, h33, h7]
      refine reg (rdN w) (xval s.regs (rs1N w) - xval s.regs (rs2N w)) ?_ ?_
      · rw [d]; unfold rs1F rs2F rdF
        have := exec_sub m (w.extractLsb' 20 5) (w.extractLsb' 15 5) (w.extractLsb' 7 5)
        rw [x, x] at this; exact this
      · rw [← gx, ← gx]; exact step_sub cfg hpc ok _ _ _ (e ▸ bi)
    · unfold f3 at h3
      have d : decodeW w = .Make_instruction_R (.RTYPE (rs2F w, rs1F w, rdF w, .SLL)) := by
        simp [decodeW, h33, h7, h3]
      refine reg (rdN w) (shiftOfsll (xval s.regs (rs1N w)) (xval s.regs (rs2N w))) ?_ ?_
      · rw [d]; unfold rs1F rs2F rdF
        have := exec_sll m (w.extractLsb' 20 5) (w.extractLsb' 15 5) (w.extractLsb' 7 5)
        rw [x, x] at this; exact this
      · rw [← gx, ← gx]; exact step_sll cfg hpc ok _ _ _ (e ▸ bi)
    · unfold f3 at h3
      have d : decodeW w = .Make_instruction_R (.RTYPE (rs2F w, rs1F w, rdF w, .SRL)) := by
        simp [decodeW, h33, h7, h3]
      refine reg (rdN w) (shiftOfsrl (xval s.regs (rs1N w)) (xval s.regs (rs2N w))) ?_ ?_
      · rw [d]; unfold rs1F rs2F rdF
        have := exec_srl m (w.extractLsb' 20 5) (w.extractLsb' 15 5) (w.extractLsb' 7 5)
        rw [x, x] at this; exact this
      · rw [← gx, ← gx]; exact step_srl cfg hpc ok _ _ _ (e ▸ bi)
  rw [if_neg h33] at sh
  by_cases h23 : op w = 0x23#7
  · rw [if_pos h23] at sh
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at sh
    have a := acc.st h23
    unfold op at h23
    rcases sh with ⟨h3, e⟩ | ⟨h3, e⟩
    · rw [if_pos h3] at a; unfold f3 at h3
      have d : decodeW w = .Make_instruction_S (.STORE (immS w, rs2F w, rs1F w, 1)) := by
        simp [decodeW, h23, h3]
      obtain ⟨u, nx⟩ := step_sb cfg hpc ok (rs2N w) (rs1N w) (immS w) (e ▸ bi)
        (A := xval s.regs (rs1N w) + (immS w).signExtend 64) (by rw [gx]) ⟨a.low, a.top⟩
      rw [gx] at nx
      have ex := exec_sb m (immS w) (w.extractLsb' 20 5) (w.extractLsb' 15 5)
        (xval s.regs (rs1N w) + (immS w).signExtend 64) (by rw [x]; rfl)
        ⟨a.low, a.top, next_data (c := c) _ _ _ _ (by decide)⟩
      rw [x] at ex
      obtain ⟨t, dd⟩ := did c ins (BitVec.addInt pc 4) 0 0
        (s.mem.insert (xval s.regs (rs1N w) + (immS w).signExtend 64).toNat
          ((xval s.regs (rs2N w)).setWidth 8))
        (by rw [eff_reg, d]; exact ex) (fun k h => keepsBytes _ _ _ _ h)
      exact ⟨t, u, _, _, _, _, dd, nx⟩
    · rw [if_neg (by rw [h3]; decide)] at a; unfold f3 at h3
      have d : decodeW w = .Make_instruction_S (.STORE (immS w, rs2F w, rs1F w, 8)) := by
        simp [decodeW, h23, h3]
      obtain ⟨u, nx⟩ := step_sd cfg hpc ok (rs2N w) (rs1N w) (immS w) (e ▸ bi)
        (A := xval s.regs (rs1N w) + (immS w).signExtend 64) (by rw [gx]) ⟨a.low, a.top⟩ a.al
      rw [gx] at nx
      have ex := exec_sd m (immS w) (w.extractLsb' 20 5) (w.extractLsb' 15 5)
        (xval s.regs (rs1N w) + (immS w).signExtend 64) (by rw [x]; rfl)
        ⟨a.al, a.low, a.top, next_data (c := c) _ _ _ _ (by decide)⟩
      rw [x] at ex
      obtain ⟨t, dd⟩ := did c ins (BitVec.addInt pc 4) 0 0
        (storeBytes s.mem (xval s.regs (rs1N w) + (immS w).signExtend 64).toNat
          (le8 (xval s.regs (rs2N w))))
        (by rw [eff_reg, d]; exact ex) (fun k h => storeKeeps _ _ _ _ h)
      exact ⟨t, u, _, _, _, _, dd, nx⟩
  rw [if_neg h23] at sh
  by_cases h03 : op w = 0x03#7
  · rw [if_pos h03] at sh
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at sh
    have a := acc.ld h03
    unfold op at h03
    have byte : ∀ k : Nat, (s.mem[k]?).isSome = true → ∃ b, s.mem[k]? = some b := fun _ h =>
      Option.isSome_iff_exists.1 h
    rcases sh with ⟨h3, e⟩ | ⟨h3, e⟩
    · rw [if_pos h3] at a; unfold f3 at h3
      have d : decodeW w = .Make_instruction_L (.LOAD (immI w, rs1F w, rdF w, false, 8)) := by
        simp [decodeW, h03, h3]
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
      refine reg (rdN w) (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) ?_ ?_
      · rw [d]; unfold rs1F rdF
        obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := cat8 b0 b1 b2 b3 b4 b5 b6 b7
        exact exec_ld m (immI w) (w.extractLsb' 15 5) (w.extractLsb' 7 5) A _
          (by rw [x]; exact hA) ⟨a.al, a.low, a.top, next_data (c := c) _ _ _ _ (by decide)⟩
          (h0.trans (by rw [c0])) (h1.trans (by rw [c1])) (h2.trans (by rw [c2]))
          (h3'.trans (by rw [c3])) (h4.trans (by rw [c4])) (h5.trans (by rw [c5]))
          (h6.trans (by rw [c6])) (h7.trans (by rw [c7]))
      · exact step_ld cfg hpc ok (rdN w) (rs1N w) (immI w) (e ▸ bi) (A := A)
          (by rw [gx]; exact hA) ⟨a.low, a.top⟩ a.al h0 h1 h2 h3' h4 h5 h6 h7
    · rw [if_neg (by rw [h3]; decide)] at a; unfold f3 at h3
      have d : decodeW w = .Make_instruction_L (.LOAD (immI w, rs1F w, rdF w, true, 1)) := by
        simp [decodeW, h03, h3]
      generalize hA : xval s.regs (rs1N w) + (immI w).signExtend 64 = A at a
      obtain ⟨b0, h0⟩ := byte _ (a.there 0 (by decide))
      rw [Nat.add_zero] at h0
      refine reg (rdN w) (b0.setWidth 64) ?_ ?_
      · rw [d]; unfold rs1F rdF
        exact exec_lbu m (immI w) (w.extractLsb' 15 5) (w.extractLsb' 7 5) A _
          (by rw [x]; exact hA) ⟨a.low, a.top, next_data (c := c) _ _ _ _ (by decide)⟩ h0
      · exact step_lbu cfg hpc ok (rdN w) (rs1N w) (immI w) (e ▸ bi) (A := A)
          (by rw [gx]; exact hA) ⟨a.low, a.top⟩ h0
  rw [if_neg h03] at sh
  by_cases h63 : op w = 0x63#7
  · rw [if_pos h63] at sh
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at sh
    obtain ⟨⟨al4, which⟩, e⟩ := sh
    unfold op at h63
    have d : decodeW w = .Make_instruction_B (.BTYPE (immB w, rs2F w, rs1F w, branchOp (f3 w))) := by
      simp [decodeW, h63, f3]
    have off : Proven.boff (brO w) = (immB w).signExtend 64 := by
      have z : (brO w ++ 0#1 : BitVec 13) = immB w := by
        refine drop_zero (immB w) ?_
        unfold immB; rw [BitVec.getLsbD_append]; rfl
      show BitVec.signExtend 64 (brO w ++ 0#1) = _
      rw [z]
    have target : (pc + sign_extend (m := 64) (immB w)).toNat % 4 = 0 := by
      show (pc + (immB w).signExtend 64).toNat % 4 = 0
      exact aligned_add pc _ al (by rw [sext_mod4 _ (by decide)]; exact al4)
    have ex := exec_branch m (immB w) (w.extractLsb' 20 5) (w.extractLsb' 15 5) (branchOp (f3 w)) pc
      (next_pc s pc pc here) target
    rw [x, x] at ex
    have go : ∀ (taken_ : Bool), taken (branchOp (f3 w)) (xval s.regs (rs1N w)) (xval s.regs (rs2N w)) = taken_ →
        (∃ u, Next (F := MisaOk) (low s) u (if taken_ then pc + (immB w).signExtend 64 else pc + 4) 0 0 s.mem) →
        ∃ t u npc rd v mem, Did s t npc rd v mem ∧ Next (F := MisaOk) (low s) u npc rd v mem := by
      intro b hb ⟨u, nx⟩
      obtain ⟨t, dd⟩ := did c ins (if b then pc + (immB w).signExtend 64 else BitVec.addInt pc 4) 0 0 s.mem
        (by
          rw [d]; unfold rs1F rs2F
          refine ex.trans ?_
          rw [show (fin (w.extractLsb' 15 5)) = rs1N w from rfl,
            show (fin (w.extractLsb' 20 5)) = rs2N w from rfl, hb]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [eff_reg]; rfl
          · rfl) same
      refine ⟨t, u, _, _, _, _, dd, ?_⟩
      cases b <;> exact nx
    refine go _ rfl ?_
    rcases which with ((h3 | h3) | h3) | h3 <;> rw [h3] at e ⊢ <;>
      simp only [branchOp, taken, show (1#3 = 0#3) = False by decide, show (6#3 = 0#3) = False by decide,
        show (6#3 = 1#3) = False by decide, show (6#3 = 4#3) = False by decide,
        show (6#3 = 5#3) = False by decide, show (7#3 = 0#3) = False by decide,
        show (7#3 = 1#3) = False by decide, show (7#3 = 4#3) = False by decide,
        show (7#3 = 5#3) = False by decide, show (7#3 = 6#3) = False by decide, ↓reduceIte]
    · by_cases q : xval s.regs (rs1N w) = xval s.regs (rs2N w)
      · simp only [q, beq_self_eq_true, ↓reduceIte]
        rw [← off]; exact beq_t cfg hpc ok _ _ _ (e ▸ bi) (by rw [gx, gx]; exact q)
      · simp only [beq_eq_false_iff_ne.2 q, Bool.false_eq_true, ↓reduceIte]
        exact beq_n cfg hpc ok _ _ _ (e ▸ bi) (by rw [gx, gx]; exact q)
    · by_cases q : xval s.regs (rs1N w) = xval s.regs (rs2N w)
      · simp only [q, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bne_n cfg hpc ok _ _ _ (e ▸ bi) (by rw [gx, gx]; exact q)
      · simp only [bne_iff_ne.2 q, ↓reduceIte]
        rw [← off]; exact bne_t cfg hpc ok _ _ _ (e ▸ bi) (by rw [gx, gx]; exact q)
    · have z : zopz0zI_u (xval s.regs (rs1N w)) (xval s.regs (rs2N w)) =
          decide ((xval s.regs (rs1N w)).toNat < (xval s.regs (rs2N w)).toNat) := by
        simp [zopz0zI_u, Proven.toNatInt_eq]
      rw [z]
      by_cases q : (xval s.regs (rs1N w)).toNat < (xval s.regs (rs2N w)).toNat
      · simp only [q, decide_true, ↓reduceIte]
        rw [← off]; exact bltu_t cfg hpc ok _ _ _ (e ▸ bi) (by rw [gx, gx]; exact q)
      · simp only [q, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bltu_n cfg hpc ok _ _ _ (e ▸ bi) (by rw [gx, gx]; exact q)
    · have z : zopz0zKzJ_u (xval s.regs (rs1N w)) (xval s.regs (rs2N w)) =
          decide (¬(xval s.regs (rs1N w)).toNat < (xval s.regs (rs2N w)).toNat) := by
        simp [zopz0zKzJ_u, Proven.toNatInt_eq]
      rw [z]
      by_cases q : (xval s.regs (rs1N w)).toNat < (xval s.regs (rs2N w)).toNat
      · simp only [q, not_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bgeu_n cfg hpc ok _ _ _ (e ▸ bi) (by rw [gx, gx]; exact q)
      · simp only [q, not_false_eq_true, decide_true, ↓reduceIte]
        rw [← off]; exact bgeu_t cfg hpc ok _ _ _ (e ▸ bi) (by rw [gx, gx]; exact q)
  rw [if_neg h63] at sh
  by_cases h6f : op w = 0x6f#7
  · rw [if_pos h6f] at sh
    simp only [Bool.and_eq_true, beq_iff_eq] at sh
    obtain ⟨al4, e⟩ := sh
    unfold op at h6f
    have d : decodeW w = .Make_instruction_J (.JAL (immJ w, rdF w)) := by simp [decodeW, h6f]
    have off : Proven.joff (jalO w) = (immJ w).signExtend 64 := by
      have z : (jalO w ++ 0#1 : BitVec 21) = immJ w := by
        refine drop_zero (immJ w) ?_
        unfold immJ; rw [BitVec.getLsbD_append]; rfl
      show BitVec.signExtend 64 (jalO w ++ 0#1) = _
      rw [z]
    have target : (pc + sign_extend (m := 64) (immJ w)).toNat % 4 = 0 := by
      show (pc + (immJ w).signExtend 64).toNat % 4 = 0
      exact aligned_add pc _ al (by rw [sext_mod4 _ (by decide)]; exact al4)
    have ex := exec_jal m (immJ w) (w.extractLsb' 7 5) pc (BitVec.addInt pc 4) (next_pc s pc pc here)
      (Restricted.Kernel.next_npc s pc) target
    obtain ⟨u, nx⟩ := step_jal cfg hpc ok (rdN w) (jalO w) (e ▸ bi)
    rw [off] at nx
    obtain ⟨t, dd⟩ := did c ins (pc + (immJ w).signExtend 64) (rdN w) (pc + 4) s.mem
      (by rw [d]; exact ex) same
    exact ⟨t, u, _, _, _, _, dd, nx⟩
  rw [if_neg h6f] at sh
  by_cases h67 : op w = 0x67#7
  · rw [if_pos h67] at sh
    have a4 := acc.jr h67
    have e := beq_iff_eq.1 sh
    unfold op at h67
    have d : decodeW w = .Make_instruction_J (.JALR (immI w, rs1F w, rdF w)) := by simp [decodeW, h67]
    have ex := exec_jalr_link m (immI w) (w.extractLsb' 15 5) (w.extractLsb' 7 5)
      (xval s.regs (rs1N w) + (immI w).signExtend 64) (BitVec.addInt pc 4) (by rw [x]; rfl) a4
      (Restricted.Kernel.next_npc s pc)
    obtain ⟨u, nx⟩ := step_jalr cfg hpc ok (rdN w) (rs1N w) (immI w) (e ▸ bi)
      (by rw [gx]; omega)
    rw [gx] at nx
    obtain ⟨t, dd⟩ := did c ins (xval s.regs (rs1N w) + (immI w).signExtend 64) (rdN w) (pc + 4) s.mem
      (by rw [d]; exact ex) same
    exact ⟨t, u, _, _, _, _, dd, nx⟩
  rw [if_neg h67] at sh
  exact absurd sh (by decide)

end Link
