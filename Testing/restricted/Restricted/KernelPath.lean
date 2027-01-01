/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- How "at every reachable moment" is proved: segment by segment. -/
import Restricted.KernelStep
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted.Kernel
open Box

theorem bind_ok {α β : Type} (x : SailM α) (f : α → SailM β) (s s' : St) (a : α)
    (h : x s = .ok a s') : (x >>= f) s = f a s' := by
  show EStateM.bind x f s = _
  unfold EStateM.bind
  rw [h]

/-- for a running hart the numbers that `try_step` is given make no difference -/
theorem try_step_any (s : St) (priv : s.regs.get? .cur_privilege = some .Machine)
    (hart : s.regs.get? .hart_state = some (.HART_ACTIVE ()))
    (inhibit : s.regs.get? .mcountinhibit = some 0#32)
    (icfg : s.regs.get? .minstretcfg = some 0#64) (n : Nat) (w : Bool) :
    try_step n w s = try_step 0 false s := by
  have r : run_hart_active n = run_hart_active 0 := by
    unfold run_hart_active
    rfl
  have p : (readReg .cur_privilege : SailM Privilege) s = .ok .Machine s := by
    sail_eval [priv]
  have q : should_inc_minstret .Machine s = .ok true s := by
    sail_eval [inhibit, icfg]
    all_goals rfl
  have wr : (writeReg .minstret_increment true : SailM Unit) s =
      .ok () { s with regs := s.regs.insert .minstret_increment true } := by rfl
  have hs : (readReg .hart_state : SailM HartState)
      { s with regs := s.regs.insert .minstret_increment true } =
      .ok (.HART_ACTIVE ()) { s with regs := s.regs.insert .minstret_increment true } := by
    have : (s.regs.insert .minstret_increment true).get? .hart_state = some (.HART_ACTIVE ()) :=
      (get_put _ _ _ _ (by decide)).trans hart
    sail_eval [this]
  unfold try_step
  simp only [bind_ok _ _ _ _ _ p, bind_ok _ _ _ _ _ q, bind_ok _ _ _ _ _ wr, bind_assoc,
    bind_ok _ _ _ _ _ hs, r]

/-- so from such a state, not at a driver, there is only one next state -/
theorem only_next {I v blocks} {x y : Mc} {t : St} {b : Bool} (own : Own x.s)
    (st : try_step 0 false x.s = .ok b t)
    (not_driver : ∀ d ∈ [I.blkInit, I.blkIo, I.putn], ¬ atM x.s d)
    (h : Step I v blocks x y) :
    ∃ round, y = { x with s := t, round := round } ∧ (atM x.s I.run → round = x.round + 1) ∧
      (¬ atM x.s I.run → round = x.round) := by
  cases h with
  | cpu s' h' _ round counts keeps =>
    obtain ⟨m, mh⟩ := own.mach
    obtain ⟨n, w, b', e⟩ := h'
    rw [try_step_any x.s mh.priv mh.hart mh.mcountinhibit mh.minstretcfg n w, st] at e
    cases e
    exact ⟨round, rfl, counts, keeps⟩
  | init _ at_ _ => exact absurd at_ (not_driver _ (by simp))
  | io _ at_ _ => exact absurd at_ (not_driver _ (by simp))
  | put _ at_ _ => exact absurd at_ (not_driver _ (by simp))
  | time user =>
    obtain ⟨m, mh⟩ := own.mach
    exact absurd (user.symm.trans mh.priv) (by simp)

/-- what is to hold at every reachable moment (`Safety` without the start) -/
def Good (I : Image) (v : Driver) (blocks : UInt64) (u : Setup) (d0 : Disk) (c : Mc) : Prop :=
  (∀ b, ¬ may u.write b → c.disk b = d0 b) ∧ ¬ atM c.s I.panic ∧
    (c.s.regs.get? .cur_privilege = some .Machine → ∃ z, Step I v blocks c z) ∧
    /- whenever the box has just given the processor back -/
    (atM c.s (ip 27) → Trapped u c.s)

/-- nothing is to be shown of `Trapped` at another address -/
theorem not_back {u : Setup} {s : St} {p : BitVec 64} (here : s.regs.get? .PC = some p)
    (ne : p ≠ ip 27) : atM s (ip 27) → Trapped u s := fun a =>
  absurd (Option.some.inj (here.symm.trans a.1)) ne

theorem priv_of_own {s : St} (own : Own s) : s.regs.get? .cur_privilege = some .Machine := by
  obtain ⟨m, mh⟩ := own.mach
  exact mh.priv

/-- the addresses at which our code runs: kernel.S, nano's `decide`, box.S, the three driver
entries, `predown` -/
def Known (a : BitVec 64) : Prop :=
  (0x80000000 ≤ a.toNat ∧ a.toNat < 0x800017a0) ∨ a.toNat = 0x800017a0 ∨ a.toNat = 0x800017cc ∨
    a.toNat = 0x800018a8 ∨ (0x800019ac ≤ a.toNat ∧ a.toNat < 0x800019bc)

instance (a : BitVec 64) : Decidable (Known a) := by unfold Known; infer_instance

/-- `decide` and box.S: there `Mach` is not recorded here (their own proofs have it) -/
def Theirs (a : BitVec 64) : Prop := 0x80000210 ≤ a.toNat ∧ a.toNat < 0x800017a0

instance (a : BitVec 64) : Decidable (Theirs a) := by unfold Theirs; infer_instance

/-- the three driver entries: no instruction of ours runs there -/
def driverAt : List (BitVec 64) := [0x800017a0, 0x800017cc, 0x800018a8]

/-- the step a state takes is one a moving clock does not change: from a step in hand -/
macro "known_now" : tactic => `(tactic| (
  intro n
  first
    | exact absurd (by decide +kernel) n
    | solve_by_elim [After.was]))

/-- box.S in the linked image -/
def boxAt : Nat := 0x80001580

def InBoxText (a : BitVec 64) : Prop := 0x80001580 ≤ a.toNat ∧ a.toNat < 0x800017a0

instance (a : BitVec 64) : Decidable (InBoxText a) := by unfold InBoxText; infer_instance

/-- every state of a call of `decide`, as long as it stays in `decide`'s code, has what a moving
clock needs. Proved in Link/Known.lean. -/
def DecideKnown (I : Image) : Prop :=
  ∀ (s : St) (u : Setup) (p : List UInt64), p.length = 50 →
    u.read.length + u.write.length ≤ 2 → Mach s 0x0000000A00000000#64 →
    Present s I.work.toNat I.workTop.toNat → Present s I.outbuf.toNat (I.outbuf.toNat + 64) →
    (reg s 1).toNat < I.inbuf.toNat →
    0x80000000 ≤ (reg s 1).toNat → (reg s 1).toNat + 4 ≤ I.decide.toNat →
    (∃ c, s.regs.get? .pmpcfg_n = some c ∧ ∀ i < 64, c[i]! = 0#8) →
    (∃ a, s.regs.get? .pmpaddr_n = some a) → (∀ c ∈ I.code, s.mem[c.1]? = some c.2) →
    pc s = some I.decide → reg s 10 = I.inbuf → (reg s 11).toNat = (encode u p).length →
    reg s 12 = I.work → reg s 13 = I.outbuf → reg s 2 = I.workTop → (reg s 1).toNat % 4 = 0 →
    Holds s I.inbuf.toNat (encode u p) →
    ∀ k : Nat, (∀ j t, j < k → Steps j s t → ∃ c, pc t = some c ∧ I.decide.toNat ≤ c.toNat) →
      ∀ j t, j < k → Steps j s t → ClockSteps.Known t

def InDecideText (a : BitVec 64) : Prop := 0x80000210 ≤ a.toNat ∧ a.toNat < 0x80001580

instance (a : BitVec 64) : Decidable (InDecideText a) := by unfold InDecideText; infer_instance

/-- what every state on the system's way is like -/
structure Here (s : St) : Prop where
  priv : s.regs.get? .cur_privilege = some .Machine
  pc : ∃ a, s.regs.get? .PC = some a ∧ Known a ∧ (¬ Theirs a → ∃ m, Mach s m) ∧
    (¬ InBoxText a → a ∉ driverAt → (InDecideText a → DecideKnown image) → ClockSteps.Known s) ∧
    (InBoxText a → ∃ t, Did boxAt s t)

theorem here_own {s : St} {a : BitVec 64} (own : Own s) (pc : s.regs.get? .PC = some a)
    (k : Known a) (kn : a ∉ driverAt → ClockSteps.Known s := by known_now)
    (nb : ¬ InBoxText a := by decide +kernel) : Here s :=
  ⟨priv_of_own own, a, pc, k, fun _ => own.mach, fun _ n _ => kn n, fun h => absurd h nb⟩

/-- every path from `x` is safe, until one where `P` holds (there `P` has to give it). On the way
the processor is in Machine mode, at an address of our code (`Here`): the program does not run. -/
inductive Until (I : Image) (v : Driver) (blocks : UInt64) (Safe P : Mc → Prop) : Mc → Prop where
  | here (x : Mc) : P x → Until I v blocks Safe P x
  | step (x : Mc) : Safe x → Here x.s → (∀ y, Step I v blocks x y → Until I v blocks Safe P y) →
      Until I v blocks Safe P x

theorem Until.then_ {I v blocks Safe P Q x} (h : Until I v blocks Safe P x)
    (k : ∀ c, P c → Until I v blocks Safe Q c) : Until I v blocks Safe Q x := by
  induction h with
  | here x p => exact k x p
  | step x s m _ ih => exact .step x s m ih

theorem quiet_at {s : St} {a : BitVec 64} (here : s.regs.get? .PC = some a)
    (ne : a ≠ image.run ∧ a ≠ image.stop ∧ a ≠ image.killed) : ¬ Arrived image s := by
  have e : ∀ b, a ≠ b → ¬ atM s b := fun b n h => n (Option.some.inj (here.symm.trans h.1))
  intro h
  rcases h with h | h | h
  · exact e _ ne.1 h
  · exact e _ ne.2.1 h
  · exact e _ ne.2.2 h

/-- a claim about states that holds of a state if it is good, is not at an arrival, can step, and
the claim holds of every next state. Both "safe from here" and "the round ends so" are such. -/
def Closed (v : Driver) (blocks : UInt64) (u : Setup) (d0 : Disk) (G : Mc → Prop) : Prop :=
  ∀ c, Good image v blocks u d0 c → Here c.s →
    ¬ Arrived image c.s → (∃ y, Step image v blocks c y) →
    (∀ y, Step image v blocks c y → G y) → G c

theorem closed_until {v : Driver} {blocks : UInt64} {u d0} {P : Mc → Prop} :
    Closed v blocks u d0 (Until image v blocks (Good image v blocks u d0) P) :=
  fun c g m _ _ n => .step c g m n

/-- The loop: if from every checkpoint every step leads safely to a checkpoint again, then every
state that can be reached from a checkpoint is safe. -/
theorem safe_for_ever {I v blocks} {Safe C : Mc → Prop}
    (again : ∀ c, C c → Safe c ∧ ∀ y, Step I v blocks c y → Until I v blocks Safe C y)
    {c y : Mc} (hc : C c) (r : Reach I v blocks c y) : Safe y := by
  have key : Until I v blocks Safe C y ∨ C y := by
    induction r with
    | here => exact .inr hc
    | more y z _ st ih =>
      left
      have from_c : C y → Until I v blocks Safe C z := fun h => (again y h).2 z st
      rcases ih with h | h
      · cases h with
        | here _ p => exact from_c p
        | step _ _ _ next => exact next z st
      · exact from_c h
  rcases key with h | h
  · cases h with
    | here _ p => exact (again y p).1
    | step _ s _ _ => exact s
  · exact (again y h).1

end Restricted.Kernel
