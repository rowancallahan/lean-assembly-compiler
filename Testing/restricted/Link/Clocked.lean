/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `NanoDoes` with a moving clock: `mtime`, `mcycle`, `mip` take any values before any step of the
call. The call still ends after `k` steps with the same answer and memory. No interrupt is taken,
whatever `mip` says: `mstatus.MIE = 0` at every state (`Mach.mie0`, part of the conclusion). -/
import Link.NanoDoes

namespace Link
open LeanRV64D LeanRV64D.Functions Sail Restricted Restricted.Kernel
open Proven (xregs xval)
open Restricted.Kernel (pc reg)
open Box (Setup encode)
open ClockSteps (Agree)

theorem moving_loose : moving ⊆ ClockSteps.loose := by
  intro r h
  simp only [moving, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem agree_refl (s : St) : Agree moving s s := ⟨⟨fun _ _ => rfl, fun _ h => h⟩, rfl⟩

/-- Safety's time step keeps the agreement -/
theorem agree_time {s t : St} (a : Agree moving s t) (x y z : BitVec 64) :
    Agree moving s (clocked t x y z) := by
  refine ⟨⟨fun r hr => ?_, fun r c => ?_⟩, a.mem⟩
  · have n : Register.mtime ≠ r ∧ Register.mcycle ≠ r ∧ Register.mip ≠ r := by
      simp only [moving, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact ⟨Ne.symm hr.1, Ne.symm hr.2.1, Ne.symm hr.2.2⟩
    show (((t.regs.insert .mtime x).insert .mcycle y).insert .mip z).get? r = _
    rw [get_put _ _ _ _ n.2.2, get_put _ _ _ _ n.2.1, get_put _ _ _ _ n.1]
    exact a.regs.same r hr
  · show (((t.regs.insert .mtime x).insert .mcycle y).insert .mip z).contains r = true
    simp only [Std.ExtDHashMap.contains_insert, Bool.or_eq_true]
    exact .inr (.inr (.inr (a.regs.there r c)))

theorem mach_keeps {s t : St} {m} (h : Mach s m) (k : Keeps s t) : Mach t m := by
  have g : ∀ r : Register, r ∉ xregs → r ≠ .PC → r ≠ .nextPC → r ≠ .minstret →
      r ≠ .minstret_increment → t.regs.get? r = s.regs.get? r := k.csr
  have st : ∀ r : Register, (∃ v, s.regs.get? r = some v) → ∃ v, t.regs.get? r = some v := fun r hv => by
    have c : t.regs.contains r = true := by
      refine k.there r ?_
      rw [Std.ExtDHashMap.contains_eq_isSome_get?]
      obtain ⟨v, e⟩ := hv; rw [e]; rfl
    rw [Std.ExtDHashMap.contains_eq_isSome_get?] at c
    exact Option.isSome_iff_exists.1 c
  have f := fun r h1 h2 h3 h4 h5 => g r h1 h2 h3 h4 h5
  exact
    { priv := (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.priv
      hart := (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.hart
      misa := (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.misa
      mstatus := (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.mstatus
      mie0 := h.mie0, mprv := h.mprv, sxl := h.sxl
      mcountinhibit := (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.mcountinhibit
      minstretcfg := (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.minstretcfg
      minstret := st _ h.minstret
      mideleg := st _ h.mideleg
      mip := st _ h.mip
      mie := st _ h.mie
      sig_meip := st _ h.sig_meip
      sig_seip := st _ h.sig_seip
      elp := (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.elp
      mseccfg := (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.mseccfg
      htif := (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.htif
      pma := (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.pma
      xs := fun r hr => k.there r (h.xs r hr) }

theorem steps_append {a b c : St} {i j : Nat} (x : Steps i a b) (y : Steps j b c) : Steps (i + j) a c := by
  induction x with
  | nil => rwa [Nat.zero_add]
  | @cons k s t u one _ ih =>
    rw [Nat.add_right_comm]
    exact .cons one (ih y)

theorem clocked_of_runs (I : Image) (h : NanoRuns I) : NanoDoesClocked I := by
  intro s u p h1 h2 mach h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  obtain ⟨k, f, steps, before, ret, a0, a1, out, same⟩ :=
    h s u p h1 h2 mach h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  refine ⟨k, fun j t => j ≤ k ∧ ∃ v, Steps j s v ∧ Agree moving v t, ⟨Nat.zero_le _, s, .nil _, agree_refl s⟩,
    fun j t ⟨le, v, st, a⟩ x y z => ⟨le, v, st, agree_time a x y z⟩, ?_, ?_⟩
  · intro j t lt ⟨le, v, st, a⟩
    obtain ⟨-, kept, go⟩ := before j v le st
    obtain ⟨⟨c, hc, lo, hi⟩, -, v', -, moves, one⟩ := go lt
    obtain ⟨t', next, a'⟩ := moves t a
    have fixed : ∀ r : Register, r ∉ moving → t.regs.get? r = v.regs.get? r := fun r hr => a.regs.same r hr
    exact ⟨⟨c, (fixed .PC (by decide)).trans hc, lo, hi⟩,
      a.mach moving_loose (mach_keeps mach kept), t', next, lt, v', steps_append st one, a'⟩
  · intro t ⟨_, v, st, a⟩
    have e : v = f := (before k v (Nat.le_refl _) st).1 rfl
    subst e
    have x : ∀ j, reg t j = reg v j := fun j => a.x moving_loose j (.inr (by decide))
    have mem : t.mem = v.mem := a.mem
    refine ⟨⟨(a.regs.same .PC (by decide)).trans ret.back, fun j hj => (x j).trans (ret.saved j hj),
      fun r q1 q2 q3 q4 q5 q6 => (a.regs.same r q6).trans (ret.csr r q1 q2 q3 q4 q5),
      fun r c => a.regs.there r (ret.there r c), fun n c => mem ▸ ret.bytes n c⟩,
      (x 10).trans a0, (x 11).trans a1, fun i hi => ?_, fun n hn => ?_⟩
    · rw [mem]; exact out i hi
    · rw [mem]; exact same n hn

theorem nanoDoesClocked : NanoDoesClocked image := clocked_of_runs image nanoRuns

#print axioms nanoDoesClocked
#print axioms nanoDoes

end Link
