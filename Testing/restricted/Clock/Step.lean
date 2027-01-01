/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- A step from two states that differ only in mtime, mcycle, mip ends in two such states.
`step_clock`: for any instruction whose `execute` does so. `addi_clock`: the first kind. -/
import Restricted.KernelTrip

namespace ClockSteps
open LeanRV64D LeanRV64D.Functions Sail Restricted Box
open Restricted.Kernel (clocked clocked_other)
open Proven (xregs xval xset)

theorem mach_clock {s : St} {m} (h : Mach s m) (a b c : BitVec 64) : Mach (clocked s a b c) m := by
  have k := fun r (h1 : r ≠ Register.mtime) (h2 : r ≠ .mcycle) (h3 : r ≠ .mip) =>
    clocked_other s a b c r h1 h2 h3
  refine
    { priv := (k _ (by decide) (by decide) (by decide)).trans h.priv
      hart := (k _ (by decide) (by decide) (by decide)).trans h.hart
      misa := (k _ (by decide) (by decide) (by decide)).trans h.misa
      mstatus := (k _ (by decide) (by decide) (by decide)).trans h.mstatus
      mie0 := h.mie0, mprv := h.mprv, sxl := h.sxl
      mcountinhibit := (k _ (by decide) (by decide) (by decide)).trans h.mcountinhibit
      minstretcfg := (k _ (by decide) (by decide) (by decide)).trans h.minstretcfg
      minstret := still (k _ (by decide) (by decide) (by decide)) h.minstret
      mideleg := still (k _ (by decide) (by decide) (by decide)) h.mideleg
      mip := ⟨c, by simp [clocked, Std.ExtDHashMap.get?_insert]⟩
      mie := still (k _ (by decide) (by decide) (by decide)) h.mie
      sig_meip := still (k _ (by decide) (by decide) (by decide)) h.sig_meip
      sig_seip := still (k _ (by decide) (by decide) (by decide)) h.sig_seip
      elp := (k _ (by decide) (by decide) (by decide)).trans h.elp
      mseccfg := (k _ (by decide) (by decide) (by decide)).trans h.mseccfg
      htif := (k _ (by decide) (by decide) (by decide)).trans h.htif
      pma := (k _ (by decide) (by decide) (by decide)).trans h.pma
      xs := fun r hr => by
        have := h.xs r hr
        simp only [clocked, Std.ExtDHashMap.contains_insert, this, Bool.or_true] }

theorem code_clock {s : St} {pc w} (h : Code s pc w) (a b c : BitVec 64) :
    Code (clocked s a b c) pc w :=
  ⟨h.align, h.low, h.top, h.b0, h.b1, h.b2, h.b3,
    fun u x y => h.pmp u (x.trans (clocked_other _ _ _ _ _ (by decide) (by decide) (by decide)))
      (y.trans (clocked_other _ _ _ _ _ (by decide) (by decide) (by decide))), h.long⟩

/-- inserting another register and the clock commute -/
theorem clocked_insert (s : St) (a b c : BitVec 64) (r : Register) (v : RegisterType r)
    (h1 : r ≠ .mtime) (h2 : r ≠ .mcycle) (h3 : r ≠ .mip) :
    { clocked s a b c with regs := (clocked s a b c).regs.insert r v } =
      clocked { s with regs := s.regs.insert r v } a b c := by
  have e : (((s.regs.insert .mtime a).insert .mcycle b).insert .mip c).insert r v =
      (((s.regs.insert r v).insert .mtime a).insert .mcycle b).insert .mip c := by
    apply Std.ExtDHashMap.ext_get?
    intro q
    simp only [Std.ExtDHashMap.get?_insert, beq_iff_eq]
    by_cases q3 : Register.mip = q
    · subst q3; simp [h3]
    by_cases q2 : Register.mcycle = q
    · subst q2; simp [h2]
    by_cases q1 : Register.mtime = q
    · subst q1; simp [h1]
    simp [q1, q2, q3]
  unfold clocked
  simp only [e]

theorem next_clock (s : St) (a b c pc : BitVec 64) : next (clocked s a b c) pc = clocked (next s pc) a b c := by
  unfold next
  have x := clocked_insert s a b c .minstret_increment true (by decide) (by decide) (by decide)
  have y := clocked_insert { s with regs := s.regs.insert .minstret_increment true } a b c .nextPC
    (BitVec.addInt pc 4) (by decide) (by decide) (by decide)
  rw [← x] at y
  exact y

/-- the wrapper: any instruction whose `execute` commutes with the clock -/
theorem step_clock {s t : St} {m pc w i} {n r : BitVec 64} (a b c : BitVec 64) (h : Mach s m)
    (code : Code s pc w) (hpc : s.regs.get? .PC = some pc)
    (decode : ∀ u, Mach u m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
    (exec : execute i (next s pc) = .ok (.Retire_Success ()) t)
    (exec' : execute i (next (clocked s a b c) pc) = .ok (.Retire_Success ()) (clocked t a b c))
    (hh : t.regs.get? .hart_state = some (.HART_ACTIVE ()))
    (hn : t.regs.get? .nextPC = some n) (hm : t.regs.get? .minstret = some r)
    (hi : t.regs.get? .minstret_increment = some true) :
    ∃ u, try_step 0 false s = .ok false u ∧
      try_step 0 false (clocked s a b c) = .ok false (clocked u a b c) := by
  have k := fun q (h1 : q ≠ Register.mtime) (h2 : q ≠ .mcycle) (h3 : q ≠ .mip) =>
    clocked_other t a b c q h1 h2 h3
  refine ⟨_, step_way h code hpc decode plain exec hh hn hm hi, ?_⟩
  have st := step_way (mach_clock h a b c) (code_clock code a b c)
    ((clocked_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans hpc) decode plain exec'
    ((k _ (by decide) (by decide) (by decide)).trans hh)
    ((k _ (by decide) (by decide) (by decide)).trans hn)
    ((k _ (by decide) (by decide) (by decide)).trans hm)
    ((k _ (by decide) (by decide) (by decide)).trans hi)
  rw [st]
  have x := clocked_insert t a b c .PC n (by decide) (by decide) (by decide)
  have y := clocked_insert { t with regs := t.regs.insert .PC n } a b c .minstret (r + 1)
    (by decide) (by decide) (by decide)
  rw [← x] at y
  exact congrArg _ y

theorem clocked_xset (s : St) (a b c : BitVec 64) (rd : Fin 32) (v : BitVec 64) :
    { clocked s a b c with regs := xset (clocked s a b c).regs rd v } =
      clocked { s with regs := xset s.regs rd v } a b c := by
  unfold xset
  split
  · rfl
  all_goals (apply clocked_insert <;> decide)

theorem xval_clock (s : St) (a b c : BitVec 64) (j : Fin 32) :
    xval (clocked s a b c).regs j = xval s.regs j := by
  unfold clocked
  rw [Proven.xval_insert_other (by decide), Proven.xval_insert_other (by decide),
    Proven.xval_insert_other (by decide)]

/-- the first kind: ADDI, any registers, any immediate -/
theorem addi_clock {s : St} {m pc w} (a b c : BitVec 64) (imm : BitVec 12) (r1 rd : BitVec 5)
    (h : Mach s m) (code : Code s pc w) (hpc : s.regs.get? .PC = some pc)
    (decode : ∀ u, Mach u m → ext_decode w u = .ok (.Make_instruction_I (.ITYPE (imm, reg r1, reg rd, .ADDI))) u)
    (minstret : ∃ r, s.regs.get? .minstret = some r) :
    ∃ u, try_step 0 false s = .ok false u ∧
      try_step 0 false (clocked s a b c) = .ok false (clocked u a b c) := by
  have n := Restricted.Kernel.mach_next h pc
  have n' : Mach (next (clocked s a b c) pc) m := Restricted.Kernel.mach_next (mach_clock h a b c) pc
  have e := exec_addi n imm r1 rd
  have e' := exec_addi n' imm r1 rd
  have same : ({ next (clocked s a b c) pc with regs := (xset (next (clocked s a b c) pc).regs rd.toFin
      (xval (next (clocked s a b c) pc).regs r1.toFin + sign_extend (m := 64) imm)) } : St) =
      clocked { next s pc with regs := (xset (next s pc).regs rd.toFin
        (xval (next s pc).regs r1.toFin + sign_extend (m := 64) imm)) } a b c := by
    rw [next_clock, xval_clock]
    exact clocked_xset _ _ _ _ _ _
  rw [same] at e'
  have keep : ∀ q : Register, q ∉ xregs →
      (xset (next s pc).regs rd.toFin (xval (next s pc).regs r1.toFin + sign_extend (m := 64) imm)).get? q
        = (next s pc).regs.get? q := fun q hq => get_xset _ _ _ _ hq
  obtain ⟨r, hr⟩ := minstret
  refine step_clock a b c h code hpc decode rfl e e' (n := BitVec.addInt pc 4) (r := r)
    ((keep _ (by decide)).trans n.hart) ?_ ?_ ?_
  · exact (keep _ (by decide)).trans (Restricted.Kernel.next_npc s pc)
  · refine (keep _ (by decide)).trans ?_
    unfold next; simp [Std.ExtDHashMap.get?_insert, hr]
  · refine (keep _ (by decide)).trans ?_
    unfold next; simp [Std.ExtDHashMap.get?_insert]

end ClockSteps

#print axioms ClockSteps.addi_clock
