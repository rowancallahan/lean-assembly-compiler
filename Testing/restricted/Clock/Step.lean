/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- A step from two states that differ only in the registers of a set `E` ends in two such states.
`E` is inside `mtime`, `mcycle`, `mip`, `mtimecmp`, `x6` (= t1, where box.S has just read the
clock). -/
import Restricted.KernelTrip

namespace ClockSteps
open LeanRV64D LeanRV64D.Functions Sail Restricted Box
open Proven (xregs xval xset)

/-- the registers that two states may differ in -/
def loose : List Register := [.mtime, .mcycle, .mip, .mtimecmp, .x6]

structure Ag (E : List Register) (m m' : Proven.Regs) : Prop where
  same : ∀ r, r ∉ E → m'.get? r = m.get? r
  /-- the second state has at least the registers of the first -/
  there : ∀ r, m.contains r = true → m'.contains r = true

structure Agree (E : List Register) (s s' : St) : Prop where
  regs : Ag E s.regs s'.regs
  mem : s'.mem = s.mem
  /-- what else a state holds (`tags` and `choiceState` are `Unit`) -/
  rest : s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput

/-- what an instruction does to the registers: the same thing whatever the loose ones hold -/
structure Write (F : Proven.Regs → Proven.Regs) : Prop where
  agree : ∀ E m m', Ag E m m' → Ag E (F m) (F m')
  kept : ∀ m r, r ∈ [Register.hart_state, .minstret, .minstret_increment] → (F m).get? r = m.get? r
  stays : ∀ m r, m.contains r = true → (F m).contains r = true

theorem Write.id : Write id := ⟨fun _ _ _ h => h, fun _ _ _ => rfl, fun _ _ h => h⟩

theorem Write.comp {F G} (f : Write F) (g : Write G) : Write (F ∘ G) :=
  ⟨fun E m m' h => f.agree E _ _ (g.agree E _ _ h),
    fun m r hr => (f.kept _ r hr).trans (g.kept m r hr), fun m r h => f.stays _ r (g.stays m r h)⟩

theorem Ag.insert {E m m'} (h : Ag E m m') (r : Register) (v : RegisterType r) :
    Ag E (m.insert r v) (m'.insert r v) := by
  refine ⟨fun q hq => ?_, fun q c => ?_⟩
  · rw [Std.ExtDHashMap.get?_insert, Std.ExtDHashMap.get?_insert, h.same q hq]
  · rw [Std.ExtDHashMap.contains_insert, Bool.or_eq_true] at c ⊢
    exact c.imp_right (h.there q)

theorem Write.insert (r : Register) (v : RegisterType r)
    (hr : r ∉ [Register.hart_state, .minstret, .minstret_increment]) : Write (·.insert r v) :=
  ⟨fun _ _ _ h => h.insert r v, fun m q hq => get_put m r q v (fun e => hr (e ▸ hq)), fun m q h => by
    show (m.insert r v).contains q = true
    rw [Std.ExtDHashMap.contains_insert, h, Bool.or_true]⟩

theorem Write.xset (rd : Fin 32) (v : BitVec 64) : Write (Proven.xset · rd v) := by
  refine ⟨fun E m m' h => ?_, fun m r hr => ?_, fun m r h => ?_⟩
  · unfold Proven.xset
    split
    · exact h
    all_goals (apply h.insert)
  · refine get_xset _ _ _ _ (fun hx => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact absurd hx (by decide)
  · unfold Proven.xset
    split
    · exact h
    all_goals (rw [Std.ExtDHashMap.contains_insert, h, Bool.or_true])

theorem Agree.get {E s s'} (a : Agree E s s') (r : Register) (h : r ∉ E) :
    s'.regs.get? r = s.regs.get? r := a.regs.same r h

theorem Agree.fixed {E s s'} (a : Agree E s s') (sub : E ⊆ loose) (r : Register) (h : r ∉ loose) :
    s'.regs.get? r = s.regs.get? r := a.get r (fun e => h (sub e))

/-- an x register outside `E` reads the same -/
theorem Agree.x {E s s'} (a : Agree E s s') (sub : E ⊆ loose) (j : Fin 32)
    (h : j ≠ 6 ∨ Register.x6 ∉ E) : xval s'.regs j = xval s.regs j := by
  have g : ∀ r : Register, r ∉ loose → s'.regs.get? r = s.regs.get? r := fun r hr => a.fixed sub r hr
  obtain ⟨j, hj⟩ := j
  match j, hj with
  | 0, _ => rfl
  | 6, _ =>
    rcases h with h | h
    · exact absurd rfl h
    · exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (a.get .x6 h)
  | 1, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x1 (by decide))
  | 2, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x2 (by decide))
  | 3, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x3 (by decide))
  | 4, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x4 (by decide))
  | 5, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x5 (by decide))
  | 7, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x7 (by decide))
  | 8, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x8 (by decide))
  | 9, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x9 (by decide))
  | 10, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x10 (by decide))
  | 11, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x11 (by decide))
  | 12, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x12 (by decide))
  | 13, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x13 (by decide))
  | 14, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x14 (by decide))
  | 15, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x15 (by decide))
  | 16, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x16 (by decide))
  | 17, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x17 (by decide))
  | 18, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x18 (by decide))
  | 19, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x19 (by decide))
  | 20, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x20 (by decide))
  | 21, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x21 (by decide))
  | 22, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x22 (by decide))
  | 23, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x23 (by decide))
  | 24, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x24 (by decide))
  | 25, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x25 (by decide))
  | 26, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x26 (by decide))
  | 27, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x27 (by decide))
  | 28, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x28 (by decide))
  | 29, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x29 (by decide))
  | 30, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x30 (by decide))
  | 31, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x31 (by decide))
  | n + 32, h => exact absurd h (by omega)

theorem Agree.mach {E s s' m} (a : Agree E s s') (sub : E ⊆ loose) (h : Mach s m) : Mach s' m := by
  have g : ∀ r : Register, r ∉ loose → s'.regs.get? r = s.regs.get? r := fun r hr => a.fixed sub r hr
  have st : ∀ r : Register, (∃ v, s.regs.get? r = some v) → ∃ v, s'.regs.get? r = some v := fun r hv => by
    have c : s'.regs.contains r = true := by
      refine a.regs.there r ?_
      rw [Std.ExtDHashMap.contains_eq_isSome_get?]
      obtain ⟨v, e⟩ := hv; rw [e]; rfl
    rw [Std.ExtDHashMap.contains_eq_isSome_get?] at c
    exact Option.isSome_iff_exists.1 c
  refine
    { priv := (g _ (by decide)).trans h.priv
      hart := (g _ (by decide)).trans h.hart
      misa := (g _ (by decide)).trans h.misa
      mstatus := (g _ (by decide)).trans h.mstatus
      mie0 := h.mie0, mprv := h.mprv, sxl := h.sxl
      mcountinhibit := (g _ (by decide)).trans h.mcountinhibit
      minstretcfg := (g _ (by decide)).trans h.minstretcfg
      minstret := st _ h.minstret
      mideleg := st _ h.mideleg
      mip := st _ h.mip
      mie := st _ h.mie
      sig_meip := st _ h.sig_meip
      sig_seip := st _ h.sig_seip
      elp := (g _ (by decide)).trans h.elp
      mseccfg := (g _ (by decide)).trans h.mseccfg
      htif := (g _ (by decide)).trans h.htif
      pma := (g _ (by decide)).trans h.pma
      xs := fun r hr => a.regs.there r (h.xs r hr) }

theorem Agree.pmpFree {E s s'} (a : Agree E s s') (sub : E ⊆ loose) {x w acc}
    (h : PmpFree s x w acc) : PmpFree s' x w acc := fun t p q =>
  h t (p.trans (a.fixed sub _ (by decide))) (q.trans (a.fixed sub _ (by decide)))

theorem Agree.code {E s s' pc w} (a : Agree E s s') (sub : E ⊆ loose) (c : Code s pc w) :
    Code s' pc w :=
  ⟨c.align, c.low, c.top, a.mem ▸ c.b0, a.mem ▸ c.b1, a.mem ▸ c.b2, a.mem ▸ c.b3,
    fun u x y => c.pmp u (x.trans (a.fixed sub _ (by decide))) (y.trans (a.fixed sub _ (by decide))), c.long⟩

theorem Agree.next {E s s'} (a : Agree E s s') (pc : BitVec 64) : Agree E (next s pc) (next s' pc) :=
  ⟨(a.regs.insert _ _).insert _ _, a.mem, a.rest⟩

/-- the two states after an instruction that writes `F` and `M` -/
def put (F : Proven.Regs → Proven.Regs) (M : Restricted.Bytes → Restricted.Bytes) (u : St) : St :=
  { u with regs := F u.regs, mem := M u.mem }

theorem Agree.put {E s s'} (a : Agree E s s') {F} (f : Write F) (M) :
    Agree E (put F M s) (put F M s') :=
  ⟨f.agree E _ _ a.regs, congrArg M a.mem, a.rest⟩

/-- `i` does the same on both states -/
def Same (i : instruction) (u u' : St) : Prop :=
  ∃ F M, Write F ∧ execute i u = .ok (.Retire_Success ()) (put F M u) ∧
    execute i u' = .ok (.Retire_Success ()) (put F M u')

/-- one step, from what `execute` does: the two results may agree on another set -/
theorem step_of {E E' s s' t t' m pc w i} (a : Agree E s s') (sub : E ⊆ loose) (sub' : E' ⊆ loose)
    (h : Mach s m) (code : Code s pc w) (hpc : s.regs.get? .PC = some pc)
    (decode : ∀ u, Mach u m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
    (e : execute i (next s pc) = .ok (.Retire_Success ()) t)
    (e' : execute i (next s' pc) = .ok (.Retire_Success ()) t') (after : Agree E' t t')
    (k : ∀ q, q ∈ [Register.hart_state, .minstret, .minstret_increment] →
      t.regs.get? q = (next s pc).regs.get? q)
    (np : t.regs.contains .nextPC = true) (minstret : ∃ r, s.regs.get? .minstret = some r) :
    ∃ u u', try_step 0 false s = .ok false u ∧ try_step 0 false s' = .ok false u' ∧ Agree E' u u' := by
  obtain ⟨r, hr⟩ := minstret
  have n := Restricted.Kernel.mach_next h pc
  have hh : t.regs.get? .hart_state = some (.HART_ACTIVE ()) := (k _ (by simp)).trans n.hart
  have hm : t.regs.get? .minstret = some r := by
    rw [k _ (by simp)]; unfold Restricted.next; simp [Std.ExtDHashMap.get?_insert, hr]
  have hi : t.regs.get? .minstret_increment = some true := by
    rw [k _ (by simp)]; unfold Restricted.next; simp [Std.ExtDHashMap.get?_insert]
  rw [Std.ExtDHashMap.contains_eq_isSome_get?] at np
  obtain ⟨v, hn⟩ := Option.isSome_iff_exists.1 np
  have same' : ∀ q, q ∉ loose → t'.regs.get? q = t.regs.get? q := fun q hq => after.fixed sub' q hq
  have st := step_way h code hpc decode plain e hh hn hm hi
  have st' := step_way (a.mach sub h) (a.code sub code) ((a.fixed sub _ (by decide)).trans hpc) decode
    plain e' ((same' _ (by decide)).trans hh) ((same' _ (by decide)).trans hn)
    ((same' _ (by decide)).trans hm) ((same' _ (by decide)).trans hi)
  exact ⟨_, _, st, st', ⟨(after.regs.insert _ _).insert _ _, after.mem, after.rest⟩⟩

/-- one step of our code from two states that agree -/
theorem step {E s s' m pc w i} (a : Agree E s s') (sub : E ⊆ loose) (h : Mach s m) (code : Code s pc w)
    (hpc : s.regs.get? .PC = some pc) (decode : ∀ u, Mach u m → ext_decode w u = .ok i u)
    (plain : is_lpad_instruction i = false) (same : Same i (next s pc) (next s' pc))
    (minstret : ∃ r, s.regs.get? .minstret = some r) :
    ∃ t t', try_step 0 false s = .ok false t ∧ try_step 0 false s' = .ok false t' ∧ Agree E t t' := by
  obtain ⟨F, M, f, e, e'⟩ := same
  refine step_of a sub sub h code hpc decode plain e e' ((a.next pc).put f M)
    (fun q hq => f.kept _ q hq) (f.stays _ _ ?_) minstret
  unfold Restricted.next; simp

end ClockSteps
