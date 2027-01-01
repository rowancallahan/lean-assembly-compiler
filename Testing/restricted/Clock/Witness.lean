/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The premises can be met: the first word of the kernel, from a boot state and from the same state
with other clocks. And a wrong version is refused: t1 must be counted loose after the clock read. -/
import Clock.Words
import Restricted.KernelBoot
import Restricted.KernelStart

namespace ClockSteps
open LeanRV64D LeanRV64D.Functions Sail Restricted Box
open Restricted.Kernel
open Proven (xregs xval xset)

set_option maxRecDepth 1000000

/-- two of Safety's `clocked` states of one state agree -/
theorem agree_clocked (s : St) (t c p t' c' p' : BitVec 64) :
    Agree [.mtime, .mcycle, .mip] (clocked s t c p) (clocked s t' c' p') := by
  have same : Ag [.mtime, .mcycle, .mip] s.regs s.regs := ⟨fun _ _ => rfl, fun _ => rfl⟩
  exact ⟨((same.insert_loose .mtime (by decide) t t').insert_loose .mcycle (by decide) c c').insert_loose
    .mip (by decide) p p', rfl⟩

theorem mach_clocked {s : St} {m} (h : Mach s m) (t c p : BitVec 64) : Mach (clocked s t c p) m := by
  unfold clocked
  constructor <;> (try simp [Std.ExtDHashMap.get?_insert]) <;>
    first
      | exact h.priv | exact h.hart | exact h.misa | exact h.mstatus | exact h.mie0 | exact h.mprv
      | exact h.sxl | exact h.mcountinhibit | exact h.minstretcfg | exact h.minstret | exact h.mideleg
      | exact h.mie | exact h.sig_meip | exact h.sig_seip | exact h.elp | exact h.mseccfg
      | exact h.htif | exact h.pma
      | exact fun r hr => by simp [Std.ExtDHashMap.contains_insert, h.xs r hr]

/-- from any boot state, with any two settings of the clocks: one step of the first word -/
theorem first_word [SilentCancel] {u program x} (b : Boot image u program x) (t c p t' c' p' : BitVec 64) :
    ∃ y y', try_step 0 false (clocked x.s t c p) = .ok false y ∧
      try_step 0 false (clocked x.s t' c' p') = .ok false y' ∧ Agree [.mtime, .mcycle, .mip] y y' := by
  obtain ⟨a, r, cfg, _, _⟩ := b.machine
  have own0 : Own x.s := ⟨⟨a.m, r.1.mach⟩, ⟨a.cfg, r.1.cfg, cfg⟩, ⟨a.pa, r.1.pa⟩, r.1.nextPC⟩
  have pc0 : x.s.regs.get? .PC = some (ip 0) := b.at_start
  have at0 := atk own0 b.code 0 pc0 0x00000297#32 (by decide +kernel) _ dec_00000297 rfl (by decide)
  have keep : ∀ (q : Register), Register.mtime ≠ q → Register.mcycle ≠ q → Register.mip ≠ q →
      (clocked x.s t c p).regs.get? q = x.s.regs.get? q := fun q h1 h2 h3 => by
    unfold clocked
    simp only
    rw [get_put _ _ _ _ h3, get_put _ _ _ _ h2, get_put _ _ _ _ h1]
  have pc1 : (clocked x.s t c p).regs.get? .PC = some (ip 0) :=
    (keep _ (by decide) (by decide) (by decide)).trans pc0
  have code : Code (clocked x.s t c p) (ip 0) 0x00000297#32 :=
    ⟨at0.code.align, at0.code.low, at0.code.top, at0.code.b0, at0.code.b1, at0.code.b2, at0.code.b3,
      fun v q1 q2 => at0.code.pmp v (q1.trans (keep _ (by decide) (by decide) (by decide)))
        (q2.trans (keep _ (by decide) (by decide) (by decide))), at0.code.long⟩
  have h := mach_clocked r.1.mach t c p
  obtain ⟨y, y', s1, s2, ag, _⟩ := word_step (E := [.mtime, .mcycle, .mip]) (pc := ip 0)
    (w := 0x00000297#32) (i := .Make_instruction_U (.UTYPE (0#20, .Regidx 5#5, .AUIPC)))
    (m := a.m)
    (by unfold table
        repeat (first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem))
    (Ready.auipc 0#20 5#5 (ip 0) (by rw [next_pc]; exact pc1))
    (agree_clocked x.s t c p t' c' p') (by decide) h code pc1 at0.plain h.minstret
  exact ⟨y, y', s1, s2, ag⟩

/-- the premise of `first_word` can be met -/
theorem first_word_met [SilentCancel] : ∃ s s' y y' : St, s ≠ s' ∧ try_step 0 false s = .ok false y ∧
    try_step 0 false s' = .ok false y' ∧ Agree [.mtime, .mcycle, .mip] y y' := by
  obtain ⟨u, program, x, _, b⟩ := boot_meetable
  obtain ⟨y, y', s1, s2, ag⟩ := first_word b 0 0 0 1 0 0
  refine ⟨_, _, y, y', fun e => ?_, s1, s2, ag⟩
  have := congrArg (fun z : St => z.regs.get? .mtime) e
  simp [clocked, Std.ExtDHashMap.get?_insert] at this

/-- planted: after box.S's clock read with two clock values, no set without t1 holds the two -/
theorem t1_stays_refused {E : List Register} (h6 : Register.x6 ∉ E) (u u' : St) (t t' : BitVec 64)
    (ne : t ≠ t') : ¬ Agree E { u with regs := xset u.regs 6 t } { u' with regs := xset u'.regs 6 t' } := by
  intro a
  have e := a.regs.same .x6 h6
  change (u'.regs.insert .x6 t').get? .x6 = (u.regs.insert .x6 t).get? .x6 at e
  simp only [Std.ExtDHashMap.get?_insert_self, Option.some.injEq] at e
  exact ne e.symm

#print axioms word_step
#print axioms decide_step
#print axioms first_word_met
#print axioms t1_stays_refused
#print axioms step_minstret

end ClockSteps
