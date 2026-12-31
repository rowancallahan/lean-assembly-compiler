/- The kernel's way down: an `mret` to User leaves MPRV off, the hypothesis of statement 3. -/
import Restricted.Run
import Nano.Base.Riscv.Steps.SailEval
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted

local instance : Scope := Scope.all

/-- Writing a field of mstatus leaves the bits of `m` alone when the two do not meet. -/
theorem upd_other (m v : BitVec 64) (hi lo : Nat) (y : BitVec (hi - lo + 1))
    (h : ((BitVec.allOnes (hi - lo + 1)).zeroExtend 64 <<< lo) &&& m = 0#64) :
    Sail.BitVec.updateSubrange v hi lo y &&& m = v &&& m := by
  change Sail.BitVec.updateSubrange' v lo (hi - lo + 1) y &&& m = v &&& m
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have e := congrArg (fun z => z.getLsbD i) h
  have hy : hi - lo + 1 ≤ i - lo → y.getLsbD (i - lo) = false :=
    fun hn => BitVec.getLsbD_of_ge y _ hn
  simp only [Sail.BitVec.updateSubrange', BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, BitVec.truncate_eq_setWidth, BitVec.getLsbD_zero] at e ⊢
  cases hm : m.getLsbD i
  · simp
  · rw [hm] at e
    grind

theorem mpp_kept (v : BitVec 64) (hi lo : Nat) (y : BitVec (hi - lo + 1))
    (h : ((BitVec.allOnes (hi - lo + 1)).zeroExtend 64 <<< lo) &&& (3#64 <<< 11) = 0#64) :
    _get_Mstatus_MPP (Sail.BitVec.updateSubrange v hi lo y) = _get_Mstatus_MPP v :=
  field (upd_other _ v hi lo y h) 12 11 (by decide)

theorem mprv_kept (v : BitVec 64) (hi lo : Nat) (y : BitVec (hi - lo + 1))
    (h : ((BitVec.allOnes (hi - lo + 1)).zeroExtend 64 <<< lo) &&& (1#64 <<< 17) = 0#64) :
    _get_Mstatus_MPRV (Sail.BitVec.updateSubrange v hi lo y) = _get_Mstatus_MPRV v :=
  field (upd_other _ v hi lo y h) 17 17 (by decide)

theorem mprv_cleared (v : BitVec 64) :
    _get_Mstatus_MPRV (Sail.BitVec.updateSubrange v 17 17 0#1) = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 := by omega
  subst this
  simp [_get_Mstatus_MPRV, Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange,
    Sail.BitVec.updateSubrange']

theorem wr {β} {r : Register} {v : RegisterType r} {g : PUnit → SailM β} {s t : St} {b : β}
    (h : ((writeReg r v : SailM _) >>= g) s = .ok b t) : g () (set s r v) = .ok b t := by
  obtain ⟨_, s1, e, h⟩ := bind_ok (x := (writeReg r v : SailM _)) h
  rw [writeReg_ok e] at h
  exact h

/-- The part of a state the lemma is about. -/
def Low (s : St) : Prop := s.regs.get? .cur_privilege = some .User ∧
  ∃ m, s.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1

theorem Low.same {s t : St} (l : Low s) (h : Same s t) : Low t := by
  obtain ⟨u, m, hm, off⟩ := l
  refine ⟨(h.regs _ (by simp [fixedRegs])).trans u, ?_⟩
  have ms := h.mstatus
  rw [hm] at ms
  cases ht : t.regs.get? .mstatus with
  | none => rw [ht] at ms; cases ms
  | some m1 =>
    rw [ht] at ms
    have ms : m1 &&& execMask = m &&& execMask := Option.some.inj ms
    exact ⟨m1, rfl, by rw [← mprv_mask, ms, mprv_mask]; exact off⟩

theorem Low.other {s : St} {r : Register} {v : RegisterType r} (l : Low s)
    (h1 : r ≠ .cur_privilege) (h2 : r ≠ .mstatus) : Low (set s r v) := by
  obtain ⟨u, m, hm, off⟩ := l
  exact ⟨(get_set_ne h1).trans u, m, (get_set_ne h2).trans hm, off⟩

/-- What the model's own code after the write of MPRV keeps, seen from a User state. -/
theorem Low.run [QuietHooks] {α} [Post α] {s t : St} {x : SailM α} {a : α} (l : Low s)
    (k : Start s → K s x) (h : x s = .ok a t) : Low t :=
  l.same (same_of_K (k (Start.all l.1)) (.rfl' s) h).1

/-- An `mret` run in Machine mode with MPP = User ends in User mode with MPRV off. -/
theorem mret_to_user [QuietHooks] {s t : St} {r : ExecutionResult} {m0 : BitVec 64}
    (machine : s.regs.get? .cur_privilege = some .Machine)
    (ms : s.regs.get? .mstatus = some m0) (mpp : _get_Mstatus_MPP m0 = 0#2)
    (h : execute_Make_instruction_M (.MRET ()) s = .ok r t) : Low t := by
  have hooks : HooksOk := HooksOk.all
  unfold execute_Make_instruction_M at h
  dsimp only at h
  obtain ⟨p, hp, h⟩ := rd_ok h
  cases machine.symm.trans hp
  have no : (Privilege.Machine != Privilege.Machine) = false := by decide
  have ext : Functions.not (ext_check_xret_priv Privilege.Machine) = false := by decide
  simp only [no, ext, Bool.false_eq_true, ite_false] at h
  obtain ⟨_, _, h⟩ := rd_ok h
  -- MIE := MPIE
  obtain ⟨a, ha, h⟩ := rd_ok h
  obtain ⟨a', ha', h⟩ := rd_ok h
  cases ms.symm.trans ha
  have h := wr h
  -- MPIE := 1
  obtain ⟨b, hb, h⟩ := rd_ok h
  cases (get_set_eq _ _ _).symm.trans hb
  have h := wr h
  -- the privilege becomes MPP, which is User
  obtain ⟨c, hc, h⟩ := rd_ok h
  cases (get_set_eq _ _ _).symm.trans hc
  rw [mpp_kept _ 7 7 _ (by decide), mpp_kept _ 3 3 _ (by decide), mpp] at h
  have user : privLevel_bits_forwards (0#2, 0#1) = pure Privilege.User := by rfl
  rw [user, pure_bind] at h
  have h := wr h
  -- MPP := User
  obtain ⟨d, hd, h⟩ := rd_ok h
  obtain ⟨e, s1, k, h⟩ := bind_ok h
  have su : ∀ w, Still (currentlyEnabled .Ext_U >>= fun x => if x = true then
      pure Privilege.User else pure w : SailM Privilege) := by
    intro w
    refine still_bind ?_ (fun x => by split <;> exact still_pure _)
    unfold currentlyEnabled
    refine still_and (still_pure _) (still_bind (still_read _) (fun _ =>
      still_and (still_pure _) ?_))
    unfold currentlyEnabled
    exact still_pure _
  have same := still_of_eq (su _) k
  have h := wr h
  -- MPRV := 0, since the new privilege is not Machine
  obtain ⟨p2, s2, k2, h⟩ := bind_ok h
  have low : Low s2 := by
    obtain ⟨q, hq, k2⟩ := rd_ok k2
    have priv : q = .User := by
      rw [get_set_ne (by decide), same.1, get_set_eq] at hq
      exact (Option.some.inj hq).symm
    subst priv
    have yes : (Privilege.User != Privilege.Machine) = true := by decide
    simp only [yes, ite_true] at k2
    obtain ⟨f, hf, k2⟩ := rd_ok k2
    rw [writeReg_ok k2]
    refine ⟨?_, _, get_set_eq _ _ _, mprv_cleared _⟩
    rw [get_set_ne (by decide), get_set_ne (by decide), same.1, get_set_eq]
  clear k2
  -- the landing pad state, which writes mstatus MPELP and elp
  obtain ⟨p3, s3, k3, h⟩ := bind_ok h
  have low3 : Low s3 := by
    split at k3
    · obtain ⟨q, hq, k3⟩ := rd_ok k3
      cases low.1.symm.trans hq
      unfold zicfilp_restore_elp_on_xret at k3
      dsimp only at k3
      simp only [bind_assoc, pure_bind] at k3
      obtain ⟨g, hg, k3⟩ := rd_ok k3
      obtain ⟨g', hg', k3⟩ := rd_ok k3
      cases hg.symm.trans hg'
      have k3 := wr k3
      have low' : Low (set s2 .mstatus (Sail.BitVec.updateSubrange g 41 41
          (landing_pad_bits_backwards .NO_LP_EXPECTED))) := by
        obtain ⟨u, m, hm, off⟩ := low
        cases hm.symm.trans hg
        refine ⟨(get_set_ne (by decide)).trans u, _, get_set_eq _ _ _, ?_⟩
        rw [mprv_kept _ 41 41 _ (by decide)]
        exact off
      obtain ⟨on, s5, k5, k3⟩ := bind_ok k3
      have low5 : Low s5 := low'.run (fun st => keeps.LeanRV64D.Functions.get_xLPE st _) k5
      obtain ⟨x, s4, k4, k3⟩ := bind_ok k3
      have low4 : Low s4 := by
        split at k4 <;> (obtain ⟨_, rfl⟩ := pure_ok k4; exact low5)
      rw [writeReg_ok k3]
      exact low4.other (by decide) (by decide)
    · obtain ⟨_, rfl⟩ := pure_ok k3
      exact low
  -- callback, target, nextPC
  obtain ⟨g, _, h⟩ := rd_ok h
  obtain ⟨_, s4, k4, h⟩ := bind_ok h
  have low4 : Low s4 := by
    have e := still_of_eq (name_mstatus _) k4
    exact low3.same ⟨fun _ _ => by rw [e.1], by rw [e.1], .of_eq e.2 e.1⟩
  have noprint : get_config_print_exception () = false := by decide
  simp only [noprint, Bool.false_eq_true, ite_false, pure_bind] at h
  obtain ⟨pc, s5, k5, h⟩ := bind_ok h
  have low5 : Low s5 :=
    low4.run (fun st => keeps.LeanRV64D.Functions.prepare_xret_target st _) k5
  obtain ⟨_, s6, k6, h⟩ := bind_ok h
  obtain ⟨_, rfl⟩ := pure_ok h
  rw [set_next_pc_ok k6]
  exact low5.other (by decide) (by decide)

theorem run_mret_machine (s : St) (h : Ready s 0x30200073#32 0#64 .Machine) :
    ∃ t, execute_Make_instruction_M (.MRET ()) s = .ok RETIRE_SUCCESS t := by
  refine ⟨?_, ?w⟩
  case w => runs h

/-- The hypotheses are met: a Machine state on which `mret` runs, so ends in User, MPRV off. -/
theorem mret_witness [QuietHooks] : ∃ s t, execute_Make_instruction_M (.MRET ()) s
    = .ok RETIRE_SUCCESS t ∧ Low t := by
  have h := machine_ready 0x30200073#32 0#64 .Machine openCfg openAdr
  obtain ⟨t, run⟩ := run_mret_machine _ h
  exact ⟨_, t, run, mret_to_user h.cur_privilege h.mstatus (by decide) run⟩

end Restricted
