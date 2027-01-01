/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The kernel's state as a machine for nano's compiler proof. A step exists only if it is one that
`NanoDoes` allows: Machine mode, pc in the code, one result for all of `try_step`'s arguments, and
no register or byte goes away. So every run of this machine has these at every state. -/
import Restricted.KernelStep
import Nano.Main.RvTop
import Clock.Words

namespace Link
open LeanRV64D LeanRV64D.Functions Sail Restricted Proven.Top
open Proven (xregs xval xset)

/-- `try_step`'s arguments do not matter while the hart is not waiting -/
theorem step_args (s : St) {m} (h : Mach s m) (n : Nat) (w : Bool) :
    try_step n w s = try_step 0 false s := by
  have e : run_hart_active n = run_hart_active 0 := rfl
  have p : readReg Register.cur_privilege s = .ok .Machine s := by
    have := h.priv
    sail_eval [*]
    all_goals rfl
  have inc : should_inc_minstret .Machine s = .ok true s := by
    have := h.mcountinhibit; have := h.minstretcfg
    sail_eval [*]
    all_goals rfl
  have hart : readReg Register.hart_state { s with regs := s.regs.insert .minstret_increment true } =
      .ok (.HART_ACTIVE ()) { s with regs := s.regs.insert .minstret_increment true } := by
    have : (s.regs.insert .minstret_increment true).get? .hart_state = some (.HART_ACTIVE ()) := by
      simp [Std.ExtDHashMap.get?_insert, h.hart]
    sail_eval [*]
    all_goals rfl
  have wr : writeReg Register.minstret_increment true s =
      .ok () { s with regs := s.regs.insert .minstret_increment true } := rfl
  unfold try_step
  simp only [bind, EStateM.bind, p, inc, wr, hart, e]

structure Keeps (s t : St) : Prop where
  csr : ∀ r, r ∉ xregs → r ≠ .PC → r ≠ .nextPC → r ≠ .minstret → r ≠ .minstret_increment →
    t.regs.get? r = s.regs.get? r
  there : ∀ r, s.regs.contains r = true → t.regs.contains r = true
  bytes : ∀ a : Nat, (s.mem[a]?).isSome = true → (t.mem[a]?).isSome = true

theorem Keeps.refl (s : St) : Keeps s s := ⟨fun _ _ _ _ _ _ => rfl, fun _ h => h, fun _ h => h⟩
theorem Keeps.trans {a b c : St} (x : Keeps a b) (y : Keeps b c) : Keeps a c :=
  ⟨fun r h1 h2 h3 h4 h5 => (y.csr r h1 h2 h3 h4 h5).trans (x.csr r h1 h2 h3 h4 h5),
    fun r h => y.there r (x.there r h), fun k h => y.bytes k (x.bytes k h)⟩

/-- the machine state, the code's bounds, the return address and the byte of our code there -/
structure Q where
  (s : St) (lo hi ra : Nat) (v : Option (BitVec 8))

def Inside (q : Q) : Prop := ∃ c, q.s.regs.get? .PC = some c ∧ q.lo ≤ c.toNat ∧ c.toNat < q.hi

/-- the registers that move by themselves while our code runs -/
def moving : List Register := [.mtime, .mcycle, .mip]

/-- from every state that is `s` but for the clocks, the same step, to `t` but for the clocks -/
def Moves (s t : St) : Prop := ∀ u, ClockSteps.Agree moving s u →
  ∃ u', (∀ n w, try_step n w u = .ok false u') ∧ ClockSteps.Agree moving t u'

/-- at `s` and every state that is `s` but for the clocks: the pc is at a word of `decide`, the word
is in memory, and it has what it needs (`ClockSteps.Ready`) -/
def Known (s : St) : Prop := ∀ t, ClockSteps.Agree moving s t → ∃ pc w,
  t.regs.get? .PC = some pc ∧ w ∈ decWords ∧ Code t pc w ∧
  ∀ E : List Register, Register.x6 ∉ E →
    ClockSteps.Ready E (next t pc) 0x0000000A00000000#64 (decodeW w) E

def Goes (q : Q) (t : St) : Prop := Inside q ∧ q.s.regs.get? .cur_privilege = some .Machine ∧
  (∀ n w, try_step n w q.s = .ok false t) ∧ Keeps q.s t ∧
  t.mem[q.ra]? = q.s.mem[q.ra]? ∧ (∀ a, 2 ^ 64 ≤ a → t.mem[a]? = q.s.mem[a]?) ∧ Moves q.s t ∧ Known q.s

open Classical in
noncomputable def qStep (q : Q) : Option Q :=
  if h : ∃ t, Goes q t then some { q with s := Classical.choose h } else none

theorem qStep_of {q : Q} {t : St} (g : Goes q t) : qStep q = some { q with s := t } := by
  have h : ∃ t, Goes q t := ⟨t, g⟩
  have u := (Classical.choose_spec h).2.2.1 0 false
  rw [g.2.2.1 0 false] at u
  unfold qStep
  rw [dif_pos h]
  cases u
  rfl

theorem of_qStep {q q' : Q} (h : qStep q = some q') : q' = { q with s := q'.s } ∧ Goes q q'.s := by
  unfold qStep at h
  split at h
  · next e => cases h; exact ⟨rfl, Classical.choose_spec e⟩
  · cases h

/-- the region from 0x80000000 that nano's theorem speaks of -/
def high : PMA_Region := ⟨0x80000000#64, 0x80000000#64, ram.attributes, ram.include_in_device_tree⟩
/-- the same state with nano's region: only `pma_regions` differs -/
def low (s : St) : St := { s with regs := s.regs.insert .pma_regions [high] }

/-- what holds between instructions of nano's code -/
structure Conf (s : St) : Prop where
  mach : Mach s 0x0000000A00000000#64
  off : s.regs.get? .pmpcfg_n = some (Vector.replicate 64 0#8)
  pa : ∃ p, s.regs.get? .pmpaddr_n = some p
  pc : ∃ v, s.regs.get? .PC = some v

noncomputable def kMachine : Machine where
  State := Q
  step := qStep
  observe q := { riscvObserve q.s with
    memory := fun a => if a.toNat = q.ra then none else (q.s.mem[a.toNat]?).map UInt8.ofBitVec }
  configured q := Conf q.s
  mapping := riscvMapping
  ramStart := 0x80000000
  ramEnd := 0x100000000

end Link
