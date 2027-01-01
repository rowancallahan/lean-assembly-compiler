/- What the state right after the program's trap is: the facts `box_trip` needs. -/
import Restricted.Box
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted

def NotIntr (v : Step) : Prop := ∀ q, v ≠ .Step_Pending_Interrupt q

/-- `x` ends only in values that satisfy `P`. -/
def Ends {α} (P : α → Prop) (x : SailM α) : Prop := ∀ s a t, x s = .ok a t → P a

theorem ends_bind {α β} {P : β → Prop} {x : SailM α} {f : α → SailM β} (h : ∀ a, Ends P (f a)) :
    Ends P (x >>= f) := fun _ _ _ e => by
  obtain ⟨a, s1, _, e⟩ := bind_ok e
  exact h a _ _ _ e

theorem ends_pure {α} {P : α → Prop} {a : α} (h : P a) : Ends P (pure a) := fun _ _ _ e => by
  obtain ⟨rfl, _⟩ := pure_ok e
  exact h

theorem waiting_notintr (n : Nat) (wr : WaitReason) (bits : BitVec 32) (ex : Bool) :
    Ends NotIntr (run_hart_waiting n wr bits ex) := by
  unfold run_hart_waiting
  repeat' first
    | exact ends_pure (fun _ => by simp)
    | refine ends_bind (fun _ => ?_)
    | split
    | dsimp only

/-- The same for code with an early return: what is returned early is checked too. -/
def Ret {α} (P : α → Prop) (Q : Step → Prop) (x : SailME Step α) : Prop :=
  ∀ s r t, ExceptT.run x s = .ok r t →
    match r with | .ok a => P a | .error (.inr e) => Q e | .error (.inl _) => True

theorem ret_bind {α β} {P : β → Prop} {Q : Step → Prop} {x : SailME Step α} {f : α → SailME Step β}
    (hx : Ret (fun _ => True) Q x) (h : ∀ a, Ret P Q (f a)) : Ret P Q (x >>= f) := by
  intro s r t e
  rw [ExceptT.run_bind] at e
  obtain ⟨a, s1, k, e⟩ := bind_ok e
  cases a with
  | ok a => exact h a _ _ _ e
  | error z =>
    obtain ⟨rfl, _⟩ := pure_ok e
    cases z with
    | inl _ => trivial
    | inr z => exact hx _ _ _ k

theorem ret_pure {α} {P : α → Prop} {Q : Step → Prop} {a : α} (h : P a) : Ret P Q (pure a) := by
  intro s r t e
  obtain ⟨rfl, _⟩ := pure_ok e
  exact h

theorem ret_lift {α} {Q : Step → Prop} (x : SailM α) :
    Ret (fun _ => True) Q (liftM x : SailME Step α) := by
  intro s r t e
  change (x >>= fun a => pure (Except.ok a)) s = _ at e
  obtain ⟨a, s1, _, e⟩ := bind_ok e
  obtain ⟨rfl, _⟩ := pure_ok e
  trivial

def Got : Except (Sail.Error exception ⊕ Step) Step → Prop
  | .ok a => NotIntr a
  | .error (.inr e) => NotIntr e
  | .error (.inl _) => True

theorem ret_use {x : SailME Step Step} {s t : St} {r} (k : ExceptT.run x s = .ok r t)
    (R : Ret NotIntr NotIntr x) : Got r := by
  have := R _ _ _ k
  unfold Got
  split <;> exact this

/-- A pending interrupt is only what `dispatchInterrupt` gave, before anything else. -/
theorem active_interrupt (n : Nat) (s t : St) (q) (u : User s)
    (h : run_hart_active n s = .ok (.Step_Pending_Interrupt q) t) :
    ∃ s1, dispatchInterrupt .User s = .ok (some q) s1 := by
  unfold run_hart_active SailME.run PreSail.PreSailME.run at h
  obtain ⟨r, s2, k, h⟩ := bind_ok h
  simp only [bind_assoc] at k
  rw [@run_lift_bind Scope.all] at k
  obtain ⟨p, hp, k⟩ := rd_ok k
  cases u.symm.trans hp
  rw [@run_lift_bind Scope.all] at k
  obtain ⟨d, s1, hd, k⟩ := bind_ok k
  cases d with
  | some q' =>
    obtain ⟨i, pr⟩ := q'
    dsimp only at k
    obtain ⟨rfl, rfl⟩ := pure_ok k
    obtain ⟨e, rfl⟩ := pure_ok h
    cases e
    exact ⟨_, hd⟩
  | none =>
    dsimp only at k
    rw [pure_bind] at k
    have out := ret_use k (by
      repeat' first
        | exact ret_pure (fun _ => by simp)
        | exact ret_pure trivial
        | exact ret_lift _
        | refine ret_bind ?_ (fun _ => ?_)
        | split
        | dsimp only)
    cases r with
    | ok a =>
      obtain ⟨rfl, _⟩ := pure_ok h
      exact absurd rfl (out q)
    | error z =>
      cases z with
      | inl _ => cases h
      | inr e =>
        obtain ⟨rfl, _⟩ := pure_ok h
        exact absurd rfl (out q)

/-- With `mideleg` zero an interrupt is only ever for Machine mode. -/
theorem dispatch_machine (s t : St) (i : InterruptType) (p : Privilege) (u : User s)
    (z : s.regs.get? .mideleg = some 0#64)
    (h : dispatchInterrupt .User s = .ok (some (i, p)) t) : p = .Machine := by
  unfold dispatchInterrupt at h
  obtain ⟨x, s1, k, h⟩ := bind_ok h
  cases x with
  | none => cases (pure_ok h).1
  | some a =>
    obtain ⟨ip, p'⟩ := a
    dsimp only at h
    have e : p' = p := by
      cases q : findPendingInterrupt ip <;> rw [q] at h
      · cases (pure_ok h).1
      · cases (pure_ok h).1; rfl
    subst e
    unfold getPendingSet at k
    obtain ⟨on, s2, k1, k⟩ := bind_ok (x := currentlyEnabled .Ext_S) k
    have r1 := still_of_eq still_ext_S k1
    -- in both branches the delegated set is empty
    cases on
    all_goals simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind] at k
    all_goals try (obtain ⟨v, hv, k⟩ := rd_ok k; rw [r1.1, z] at hv; cases hv)
    all_goals
      obtain ⟨mip, s4, _, k⟩ := bind_ok k
      try simp only [bind_assoc, pure_bind] at k
      obtain ⟨mie1, _, k⟩ := rd_ok k
      obtain ⟨mie2, _, k⟩ := rd_ok k
      obtain ⟨a, s5, _, k⟩ := bind_ok k
      obtain ⟨b, s6, _, k⟩ := bind_ok k
      have z0 : zeros (n := 64) = 0#64 := by rfl
      simp only [z0, BitVec.and_zero, bne_self_eq_false, Bool.and_false, Bool.false_eq_true,
        ite_false] at k
      split at k
      · cases (pure_ok k).1; rfl
      · cases (pure_ok k).1

/-- What a trap into Machine mode leaves: interrupts off, no landing pad expected. -/
def Off (t : St) : Prop :=
  t.regs.get? .cur_privilege = some .Machine ∧
  (∃ m, t.regs.get? .mstatus = some m ∧ _get_Mstatus_MIE m = 0#1 ∧ _get_Mstatus_MPP m ≠ 2#2) ∧ t.regs.get? .elp = some 0#1

theorem elp_off {p : Privilege} {s t : St} {u : Unit} (h : zicfilp_preserve_elp_on_trap p s = .ok u t) :
    t.regs.get? .elp = some 0#1 := by
  unfold zicfilp_preserve_elp_on_trap reset_elp at h
  have z : landing_pad_bits_backwards .NO_LP_EXPECTED = 0#1 := by rfl
  cases p <;> simp only [bind_assoc] at h
  case Machine =>
    obtain ⟨_, _, h⟩ := rd_ok h
    obtain ⟨_, _, h⟩ := rd_ok h
    obtain ⟨_, s1, _, h⟩ := bind_ok (x := writeReg _ _) h
    have e := writeReg_ok h
    subst e
    exact (get_set_eq _ _ _).trans (congrArg some z)
  case Supervisor =>
    obtain ⟨_, _, h⟩ := rd_ok h
    obtain ⟨_, _, h⟩ := rd_ok h
    obtain ⟨_, s1, _, h⟩ := bind_ok (x := writeReg _ _) h
    have e := writeReg_ok h
    subst e
    exact (get_set_eq _ _ _).trans (congrArg some z)
  all_goals
    obtain ⟨_, _, h1, _⟩ := bind_ok h
    exact absurd h1 error_not_ok

theorem mie_clear (v : BitVec 64) (y : BitVec 2) :
    _get_Mstatus_MIE (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange v 3 3 0#1) 12 11 y)
      = 0#1 := by
  unfold _get_Mstatus_MIE Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
    Sail.BitVec.extractLsb
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 := by omega
  subst this
  simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb']

/-- The trap writes a privilege into MPP, never the reserved value. -/
theorem mpp_legal (v : BitVec 64) (p : Privilege) :
    _get_Mstatus_MPP (Sail.BitVec.updateSubrange v 12 11 (privLevel_to_bits p)) ≠ 2#2 := by
  have : _get_Mstatus_MPP (Sail.BitVec.updateSubrange v 12 11 (privLevel_to_bits p))
      = privLevel_to_bits p := by
    unfold _get_Mstatus_MPP Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
      Sail.BitVec.extractLsb
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;>
      simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb']
  rw [this]
  cases p <;> decide

theorem hartZicfilp : hartSupports .Ext_Zicfilp = true := by simp [hartSupports]

theorem trap_off {c : TrapCause} {pc x : BitVec 64} {info : Option (BitVec 64)}
    {ext : Option Unit} {s t : St} (h : trap_handler .Machine c pc info ext s = .ok x t) :
    Off t := by
  unfold trap_handler at h
  have noprint : (get_config_print_exception () || get_config_print_interrupt ()) = false := by
    decide
  simp only [noprint, hartZicfilp, Bool.false_eq_true, ite_false, ite_true, pure_bind] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok (x := zicfilp_preserve_elp_on_trap _) h
  have elp := elp_off h1
  try dsimp only at h
  obtain ⟨_, _, h⟩ := rd_ok h
  obtain ⟨_, a2, w2, h⟩ := bind_ok (x := writeReg _ _) h
  obtain ⟨_, _, h⟩ := rd_ok h
  obtain ⟨_, a3, w3, h⟩ := bind_ok (x := writeReg _ _) h
  obtain ⟨_, _, h⟩ := rd_ok h
  obtain ⟨_, _, h⟩ := rd_ok h
  obtain ⟨_, a4, w4, h⟩ := bind_ok (x := writeReg _ _) h
  obtain ⟨_, _, h⟩ := rd_ok h
  obtain ⟨_, a5, w5, h⟩ := bind_ok (x := writeReg _ _) h
  obtain ⟨m5, hm5, h⟩ := rd_ok h
  obtain ⟨_, _, h⟩ := rd_ok h
  obtain ⟨_, a6, w6, h⟩ := bind_ok (x := writeReg _ _) h
  obtain ⟨_, a7, w7, h⟩ := bind_ok (x := writeReg _ _) h
  obtain ⟨_, a8, w8, h⟩ := bind_ok (x := writeReg _ _) h
  obtain ⟨_, a9, w9, h⟩ := bind_ok (x := writeReg _ _) h
  obtain ⟨_, a10, k, h⟩ := bind_ok (x := track_trap _ _ _) h
  have r := still_of_eq (still_track _ _ _) k
  obtain ⟨c', hc, h⟩ := rd_ok h
  obtain ⟨e, _⟩ := vector_M h
  subst e
  have e2 := writeReg_ok w2; have e3 := writeReg_ok w3; have e4 := writeReg_ok w4
  have e5 := writeReg_ok w5; have e6 := writeReg_ok w6; have e7 := writeReg_ok w7
  have e8 := writeReg_ok w8; have e9 := writeReg_ok w9
  subst e2 e3 e4 e6 e7 e8 e9
  rw [e5, get_set_eq] at hm5
  cases hm5
  unfold Off
  simp only [r.1, e5, get_set, reduceCtorEq, dite_false, dite_true]
  exact ⟨trivial, ⟨_, rfl, mie_clear _ _, mpp_legal _ _⟩, elp⟩

theorem delegatee_machine {e : ExceptionType} {s t : St} {d : Privilege}
    (z : s.regs.get? .medeleg = some 0#64)
    (h : exception_delegatee e .User s = .ok d t) : d = .Machine ∧ t.regs = s.regs := by
  unfold exception_delegatee at h
  obtain ⟨v, hv, h⟩ := rd_ok h
  cases z.symm.trans hv
  simp only [pure_bind] at h
  obtain ⟨on, s1, k, h⟩ := bind_ok (x := currentlyEnabled .Ext_S) h
  have r := still_of_eq still_ext_S k
  have no : ∀ n : Nat, bit_to_bool (BitVec.access (0#64) n) = false := by
    intro n
    have : BitVec.access (0#64) n = 0#1 := by
      unfold BitVec.access
      have : (0#64)[n]! = false := by
        rw [getElem!_def]
        split <;> rename_i q
        · rw [getElem?_eq_some_iff] at q; obtain ⟨_, rfl⟩ := q; simp
        · rfl
      rw [this]; rfl
    rw [this]; rfl
  have low : zopz0zI_u (privLevel_to_bits .Machine) (privLevel_to_bits .User) = false := by rfl
  simp only [no, low, Bool.and_false, Bool.false_eq_true, ite_false] at h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  exact ⟨rfl, r.1⟩

theorem exception_off {e : sync_exception} {pc x : BitVec 64} {s t : St}
    (z : s.regs.get? .medeleg = some 0#64)
    (h : exception_handler .User e pc s = .ok x t) : Off t := by
  unfold exception_handler at h
  obtain ⟨d, s1, k, h⟩ := bind_ok (x := exception_delegatee _ _) h
  cases (delegatee_machine z k).1
  have noprint : get_config_print_exception () = false := by decide
  simp only [noprint, Bool.false_eq_true, ite_false, pure_bind] at h
  exact trap_off h

theorem off_next {x : BitVec 64} {s t : St} {u : Unit} (o : Off s)
    (h : set_next_pc x s = .ok u t) : Off t := by
  have e := set_next_pc_ok h
  subst e
  unfold Off at *
  simp only [get_set, reduceCtorEq, dite_false]
  exact o

/-- A step's outcome that leaves User mode leaves it as `Off` says. -/
theorem handler_off {sv : Step} {s t : St} {r : Unit} (u : User s)
    (med : s.regs.get? .medeleg = some 0#64)
    (intr : ∀ i p, sv = .Step_Pending_Interrupt (i, p) → p = .Machine) (good : Post.P sv)
    (h : handler sv s = .ok r t) (left : t.regs.get? .cur_privilege ≠ some .User) : Off t := by
  have stay : ∀ {w : St}, w = s → w = t → Off t := by
    rintro w rfl rfl; exact absurd u left
  unfold handler at h
  cases sv with
  | Step_Pending_Interrupt a =>
    obtain ⟨i, p⟩ := a
    cases intr i p rfl
    dsimp only at h
    unfold handle_interrupt at h
    obtain ⟨pc, _, h⟩ := rd_ok h
    obtain ⟨x, s1, k, h⟩ := bind_ok (x := trap_handler _ _ _ _ _) h
    exact off_next (trap_off k) h
  | Step_Ext_Fetch_Failure e => exact stay rfl (pure_ok h).2
  | Step_Fetch_Failure a =>
    dsimp only at h
    unfold handle_exception at h
    obtain ⟨p, hp, h⟩ := rd_ok h
    cases u.symm.trans hp
    obtain ⟨pc, _, h⟩ := rd_ok h
    obtain ⟨x, s1, k, h⟩ := bind_ok (x := exception_handler _ _ _) h
    exact off_next (exception_off med k) h
  | Step_Waiting w => exact stay rfl (hart_assert h).symm
  | Step_Execute a =>
    obtain ⟨res, bits⟩ := a
    cases res with
    | Retire_Success a => exact stay rfl (hart_assert h).symm
    | ExecuteAs a => exact absurd h error_not_ok
    | Trap a =>
      obtain ⟨p, e, pc⟩ := a
      cases (show p = .User from good p e pc rfl)
      obtain ⟨x, s1, k, h⟩ := bind_ok (x := exception_handler _ _ _) h
      exact off_next (exception_off med k) h
    | Illegal_Instruction a =>
      dsimp only at h
      unfold handle_exception at h
      obtain ⟨p, hp, h⟩ := rd_ok h
      cases u.symm.trans hp
      obtain ⟨pc, _, h⟩ := rd_ok h
      obtain ⟨x, s1, k, h⟩ := bind_ok (x := exception_handler _ _ _) h
      exact off_next (exception_off med k) h
    | Virtual_Instruction a =>
      dsimp only at h
      unfold handle_exception at h
      obtain ⟨p, hp, h⟩ := rd_ok h
      cases u.symm.trans hp
      obtain ⟨pc, _, h⟩ := rd_ok h
      obtain ⟨x, s1, k, h⟩ := bind_ok (x := exception_handler _ _ _) h
      exact off_next (exception_off med k) h
    | Enter_Wait wr =>
      try dsimp only at h
      split at h
      · exact stay rfl (hart_assert h).symm
      · have noprint : get_config_print_instr () = false := by decide
        simp only [noprint, Bool.false_eq_true, ite_false, pure_bind] at h
        have e := writeReg_ok h
        subst e
        exact absurd ((get_set_ne (by decide)).trans u) left
    | Ext_CSR_Check_Failure a => exact stay rfl (pure_ok h).2
    | Ext_ControlAddr_Check_Failure a => exact stay rfl (pure_ok h).2
    | Ext_DataAddr_Check_Failure a => exact stay rfl (pure_ok h).2
    | Ext_XRET_Priv_Failure a => exact stay rfl (pure_ok h).2

/-- One step from User with nothing delegated: it stays in User, or it is in Machine mode with
interrupts off, no landing pad expected, and the hart running. -/
theorem step_off [Scope] [HooksOk] (n : Nat) (w b : Bool) (s t : St) (h0 : Start s)
    (med : s.regs.get? .medeleg = some 0#64) (mid : s.regs.get? .mideleg = some 0#64)
    (h : try_step n w s = .ok b t) (left : t.regs.get? .cur_privilege ≠ some .User) :
    Off t ∧ t.regs.get? .hart_state = some (.HART_ACTIVE ()) := by
  have u := h0.user
  rw [try_step_eq] at h
  obtain ⟨p, hp, h⟩ := rd_ok h
  cases u.symm.trans hp
  obtain ⟨inc, s1, k, h⟩ := bind_ok (x := should_inc_minstret _) h
  have same := (same_of_K (keeps.LeanRV64D.Functions.should_inc_minstret h0 _)
    (Same.rfl' s) k).1
  obtain ⟨s2, f2, _, o2, h⟩ := wr_ok h (by decide) (by decide) (by decide)
  have f02 : Frame s s2 := (Frame.of_same same).trans f2
  have u2 : User s2 := by
    unfold User
    rw [o2 _ (by decide)]; exact (same.regs _ (by simp [fixedRegs])).trans u
  have ms2 : Stayed s s2 := ⟨u2, by rw [o2 _ (by decide)]; exact same.mstatus,
    by rw [o2 _ (by decide)]; exact same.regs _ (by simp [fixedRegs]),
    by rw [o2 _ (by decide)]; exact same.regs _ (by simp [fixedRegs])⟩
  obtain ⟨sv, s3, k1, h⟩ := bind_ok (x := first n w) h
  have h2 : Start s2 := h0.move u2 ms2.2.1 (f02.regs _ (by simp [rightsRegs]))
    (f02.regs _ (by simp [rightsRegs])) (f02.regs _ (by simp [rightsRegs]))
    (f02.regs _ (by simp [rightsRegs]))
  obtain ⟨u3, r3, _, st3, good, hart⟩ := first_spec h2 k1
  have h3 : Start s3 := h2.move u3 st3.2.1 (r3.regs _ (by simp [rightsRegs]))
    (r3.regs _ (by simp [rightsRegs])) (r3.regs _ (by simp [rightsRegs]))
    (r3.regs _ (by simp [rightsRegs]))
  have r03 : Rights s s3 := (Rights.of_frame f02).trans r3
  have intr : ∀ i p, sv = .Step_Pending_Interrupt (i, p) → p = .Machine := by
    rintro i p rfl
    unfold first at k1
    obtain ⟨hs, _, k1⟩ := rd_ok k1
    cases hs with
    | HART_WAITING a => exact absurd rfl (waiting_notintr _ _ _ _ _ _ _ k1 (i, p))
    | HART_ACTIVE a =>
      obtain ⟨s2', d⟩ := active_interrupt _ _ _ _ u2 k1
      exact dispatch_machine _ _ _ _ u2
        ((f02.regs _ (by simp [rightsRegs])).trans mid) d
  obtain ⟨_, s4, k2, h⟩ := bind_ok (x := handler sv) h
  obtain ⟨_, _, out⟩ := handler_spec h3 good k2
  have keep : ∀ q, q ≠ .PC → q ≠ .minstret → q ≠ .rvfi_pc_data →
      t.regs.get? q = s4.regs.get? q := by
    rcases (tail_spec h).2.2 with ⟨rfl, _⟩ | ⟨_, _, k⟩
    · exact fun _ _ _ _ => rfl
    · exact k
  have left4 : s4.regs.get? .cur_privilege ≠ some .User := by
    rwa [keep _ (by decide) (by decide) (by decide)] at left
  have off := handler_off u3 ((r03.regs _ (by simp [rightsRegs])).trans med) intr good k2 left4
  have active : s4.regs.get? .hart_state = some (.HART_ACTIVE ()) := by
    rcases out with stay | ⟨_, hart4⟩
    · exact absurd stay.1 left4
    rcases hart with ⟨x, rfl⟩ | a
    · have e := hart_assert k2
      subst e
      exact absurd u3 left4
    · rw [hart4]; exact a
  refine ⟨?_, ?_⟩
  · unfold Off at off ⊢
    simp only [keep .cur_privilege (by decide) (by decide) (by decide),
      keep .mstatus (by decide) (by decide) (by decide),
      keep .elp (by decide) (by decide) (by decide)]
    exact off
  · rw [keep _ (by decide) (by decide) (by decide)]; exact active

theorem UserRun.present [QuietHooks] {n : Nat} {s t : St} (run : UserRun n s t) : Present s t := by
  induction run with
  | nil _ => exact fun _ h => h
  | cons u one _ ih =>
    obtain ⟨m, f, b, e⟩ := one
    exact fun r h => ih r
      ((@step_spec Scope.all HooksOk.all m f b _ _ (Start.all u) e).2.1.2.2.1 r h)

end Restricted

namespace Restricted

/-- while the program runs no byte of memory goes away -/
theorem UserRun.noLoss [QuietHooks] {n : Nat} {s t : St} (run : UserRun n s t) : NoLoss s t := by
  induction run with
  | nil _ => exact fun _ h => h
  | cons u one _ ih =>
    obtain ⟨m, f, b, e⟩ := one
    exact fun a h => ih a
      ((@step_spec Scope.all HooksOk.all m f b _ _ (Start.all u) e).2.1.2.2.2 a h)

end Restricted
