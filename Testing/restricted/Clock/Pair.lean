/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The pairing the other way: a step of today's machine in Machine mode can be matched by a step of
the moving-clock machine, whatever the clocks show. -/
import Clock.Stuck
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace ClockReal
open Box Restricted Restricted.Kernel ClockSteps

/-- after a driver's call of today's machine, the moving-clock state built from it is alike -/
theorem inv_driver {x y y' : Mc} (i : Inv x y)
    (kept : ∀ q ∈ moved, y.s.regs.contains q = true)
    (there : ∀ q, y.s.regs.contains q = true → y'.s.regs.contains q = true)
    (csr : ∀ q : Register, q ∉ Proven.xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret →
      q ≠ .minstret_increment → y'.s.regs.get? q = y.s.regs.get? q)
    (ag : Agree loose y.s x.s) : Inv (next_ x y') y' := by
  have same : ∀ q, q ∉ moved → y'.s.regs.get? q = y.s.regs.get? q := fun q out => by
    simp only [moved, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    obtain ⟨h1, h2, h3, h4, h5⟩ := out
    exact csr q h1 h2 h3 h4 h5
  have keep : ∀ q, y'.s.regs.contains q = true → (after x.s y'.s).regs.contains q = true :=
    fun q h => by
      rw [contains_after]
      by_cases m : q ∈ moved
      · simp [m, h]
      have o : y.s.regs.contains q = true := by
        rw [Std.ExtDHashMap.contains_eq_isSome_get?, ← same q m,
          ← Std.ExtDHashMap.contains_eq_isSome_get?]
        exact h
      simp [ag.regs.there q o]
  refine ⟨.inl ⟨⟨fun q h => ?_, keep⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl,
    fun q h => there q (i.has q h), .inl (there _ (kept _ (by simp [moved])))⟩
  show (after x.s y'.s).regs.get? q = y'.s.regs.get? q
  rw [get_after]
  split
  · rename_i m
    have c := there q (kept q m)
    rw [Std.ExtDHashMap.contains_eq_isSome_get?] at c
    obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 c
    rw [e]; rfl
  rename_i out
  rw [same q out]
  exact ag.get q h

/-- THE PAIRING: today's machine steps in Machine mode, then the moving-clock machine can take the
same step, and for an instruction of ours with any `mtime`, `mcycle`, `mip` -/
theorem pair_machine [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v : Driver}
    (good : v.Good) {u : Setup} {program : List UInt8} {m0 x y y' : Mc} (fit : Fits image u)
    (boot : Boot image u program m0) (r : Reach image v u.blocks m0 y) (i : Inv x y)
    (priv : y.s.regs.get? .cur_privilege = some .Machine)
    (st : Step image v u.blocks y y') (ta tb tc : BitVec 64) :
    ∃ x', StepReal image v u.blocks x x' ∧ Inv x' y' ∧
      ((∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM y.s d) →
        StepTo (ticked x.s ta tb tc) x'.s) := by
  have drivers : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], atM y.s d →
      Agree loose y.s x.s ∧ ∀ q ∈ moved, y.s.regs.contains q = true := by
    intro d hd at_
    have out : d ∉ [image.start] ∧ ¬ InBoxText d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> decide +kernel
    refine ⟨?_, ?_⟩
    · rcases i.alike with a | ⟨⟨-, k, lo, hi, p⟩, -, -⟩
      · exact a
      refine absurd ?_ out.2
      have e : d = BitVec.ofNat 64 (boxAt + 4 * k) := Option.some.inj (at_.1.symm.trans p)
      unfold InBoxText boxAt at *
      rw [e, BitVec.toNat_ofNat]
      omega
    have inc : y.s.regs.contains .minstret_increment = true := by
      rcases i.counts with c | ⟨-, c⟩
      · exact c
      exact absurd (List.mem_singleton.2 (Option.some.inj (at_.1.symm.trans c))) out.1
    intro q hq
    simp only [moved, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | rfl | rfl | rfl | rfl
    · exact i.has q (by simp [needed, h])
    · exact i.has _ (by simp [needed])
    · exact i.has _ (by simp [needed])
    · exact i.has _ (by simp [needed])
    · exact inc
  cases st with
  | cpu s' h nd round counts keeps =>
    obtain ⟨xs, real⟩ := can_step good fit boot r priv i.alike nd ta tb tc
    obtain ⟨t, one, alike, there, inc⟩ := ours_step good fit boot r priv i.alike nd real
    obtain ⟨_, mach⟩ := mach_of_reach good fit boot r priv nd
    have e : s' = t := det mach h one
    subst e
    have nd' : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM x.s d :=
      fun d hd a => nd d hd ((i.alike.at_ d).1 a)
    refine ⟨{ x with s := xs, round := round }, .cpu x _ _ _ xs real nd' _ (fun a => ?_)
      (fun a => ?_), ⟨alike, i.disk, i.out, rfl, fun q h => there q (i.has q h), .inl inc⟩,
      fun _ => real⟩
    · rw [i.round]; exact counts ((i.alike.at_ _).1 a)
    · rw [i.round]; exact keeps (fun h => a ((i.alike.at_ _).2 h))
  | init _ at_ h =>
    obtain ⟨ag, kept⟩ := drivers _ (by simp) at_
    exact ⟨_, .init _ _ ((i.alike.at_ _).2 at_)
      (init_weaker (back_init ag kept h.there h i.disk i.out i.round)),
      inv_driver i kept h.there h.csr ag, fun n => absurd at_ (n _ (by simp))⟩
  | io _ at_ h =>
    obtain ⟨ag, kept⟩ := drivers _ (by simp) at_
    have asked := asked_of_reach good fit boot r at_
    exact ⟨_, .io _ _ ((i.alike.at_ _).2 at_)
      (io_weaker (back_io ag kept (h asked).ret.there h i.disk i.out i.round)),
      inv_driver i kept (h asked).ret.there (h asked).ret.csr ag,
      fun n => absurd at_ (n _ (by simp))⟩
  | put _ at_ h =>
    obtain ⟨ag, kept⟩ := drivers _ (by simp) at_
    exact ⟨_, .put _ _ ((i.alike.at_ _).2 at_)
      (put_weaker (back_put ag kept h.ret.there h i.disk i.out i.round)),
      inv_driver i kept h.ret.there h.ret.csr ag, fun n => absurd at_ (n _ (by simp))⟩
  | time user => rw [priv] at user; cases user

#print axioms pair_machine

end ClockReal
