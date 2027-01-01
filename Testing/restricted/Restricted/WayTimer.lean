/- The timer stops the program: a concrete way to leave User mode. -/
import Restricted.WayLand
import Restricted.WayOps
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted

theorem find_some (x : BitVec 64) (h : _get_Minterrupts_MTI x = 1#1) :
    ∃ i, findPendingInterrupt x = some i := by
  unfold findPendingInterrupt
  have : _get_Minterrupts_MTI (Mk_Minterrupts x) = 1#1 := h
  simp only [this]
  repeat' split
  all_goals first | exact ⟨_, rfl⟩ | simp_all

theorem bit7 (x : BitVec 64) (h : _get_Minterrupts_MTI x = 1#1) : x.getLsbD 7 = true := by
  have := congrArg (fun z => z.getLsbD 0) h
  simpa [_get_Minterrupts_MTI, Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb'] using this

theorem timer_dispatch (t : St) (ip mi : BitVec 64) (mti : ip.getLsbD 7 = true) (mte : mi.getLsbD 7 = true)
    (priv : t.regs.get? .cur_privilege = some .User)
    (misa : t.regs.get? .misa = some 0x800000000014112F#64)
    (mideleg : t.regs.get? .mideleg = some 0#64)
    (mip : t.regs.get? .mip = some ip) (mie : t.regs.get? .mie = some mi)
    (meip : ∃ b, t.regs.get? .sig_meip = some b) (seip : ∃ b, t.regs.get? .sig_seip = some b)
    (mstatus : ∃ m, t.regs.get? .mstatus = some m) :
    ∃ i, dispatchInterrupt .User t = .ok (some (i, .Machine)) t := by
  obtain ⟨a, ha⟩ := meip; obtain ⟨b, hb⟩ := seip; obtain ⟨m, hm⟩ := mstatus
  have ne : (Mk_Minterrupts (ip ||| _update_Minterrupts_SEI (_update_Minterrupts_MEI (0#64) a) b) &&&
      (mi &&& 18446744073709551615#64) != zeros (n := 64)) = true := by
    rw [bne_iff_ne]
    intro e
    have := congrArg (fun z => z.getLsbD 7) e
    simp only [Mk_Minterrupts, zeros, BitVec.getLsbD_and, BitVec.getLsbD_or, mti, mte] at this
    simp at this
  have ne0 : ¬ (Mk_Minterrupts (ip ||| _update_Minterrupts_SEI (_update_Minterrupts_MEI (0#64) a) b)
      &&& (mi &&& 18446744073709551615#64) = 0#64) := by
    have z : zeros (n := 64) = 0#64 := by rfl
    rw [bne_iff_ne, z] at ne
    exact ne
  have found : _get_Minterrupts_MTI
      (Mk_Minterrupts (ip ||| _update_Minterrupts_SEI (_update_Minterrupts_MEI (0#64) a) b) &&&
        (mi &&& 18446744073709551615#64)) = 1#1 := by
    unfold _get_Minterrupts_MTI Sail.BitVec.extractLsb
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have : k = 0 := by omega
    subst this
    simp [Mk_Minterrupts, mti, mte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
      BitVec.getLsbD_or]
  obtain ⟨i, hi⟩ := find_some _ found
  refine ⟨i, ?_⟩
  sail_eval frozen[LeanRV64D.Functions.findPendingInterrupt] [*, ne0]
  all_goals rfl

/-- A User state with the timer pending has a step, and that step leaves User mode. -/
theorem timer_step (t : St) (ip mi ms pc vec : BitVec 64)
    (mti : ip.getLsbD 7 = true) (mte : mi.getLsbD 7 = true)
    (priv : t.regs.get? .cur_privilege = some .User)
    (hart : t.regs.get? .hart_state = some (.HART_ACTIVE ()))
    (misa : t.regs.get? .misa = some 0x800000000014112F#64)
    (mstatus : t.regs.get? .mstatus = some ms)
    (mideleg : t.regs.get? .mideleg = some 0#64)
    (mip : t.regs.get? .mip = some ip) (mie : t.regs.get? .mie = some mi)
    (meip : ∃ b, t.regs.get? .sig_meip = some b) (seip : ∃ b, t.regs.get? .sig_seip = some b)
    (inh : t.regs.get? .mcountinhibit = some 0#32) (cfg : t.regs.get? .minstretcfg = some 0#64)
    (ret : ∃ r, t.regs.get? .minstret = some r) (elp : ∃ e, t.regs.get? .elp = some e)
    (mcause : ∃ c, t.regs.get? .mcause = some c) (mtval : ∃ c, t.regs.get? .mtval = some c)
    (mepc : ∃ c, t.regs.get? .mepc = some c) (next : ∃ c, t.regs.get? .nextPC = some c)
    (hpc : t.regs.get? .PC = some pc) (mtvec : t.regs.get? .mtvec = some vec)
    (direct : ∀ c, tvec_addr vec c = some vec) :
    ∃ w, try_step 0 false t = .ok false w ∧ w.regs.get? .cur_privilege = some .Machine ∧
      ∃ c, w.regs.get? .mcause = some c ∧ c.getLsbD 63 = true := by
  obtain ⟨r, hr⟩ := ret; obtain ⟨c, hc⟩ := mcause; obtain ⟨tv, htv⟩ := mtval
  obtain ⟨ep, hep⟩ := mepc; obtain ⟨np, hnp⟩ := next; obtain ⟨el, hel⟩ := elp
  have d : ∀ u : St, u.regs.get? .cur_privilege = some .User →
      u.regs.get? .misa = some 0x800000000014112F#64 → u.regs.get? .mideleg = some 0#64 →
      u.regs.get? .mip = some ip → u.regs.get? .mie = some mi →
      (∃ b, u.regs.get? .sig_meip = some b) → (∃ b, u.regs.get? .sig_seip = some b) →
      (∃ m, u.regs.get? .mstatus = some m) →
      ∃ i, dispatchInterrupt .User u = .ok (some (i, .Machine)) u :=
    fun u a1 a2 a3 a4 a5 a6 a7 a8 => timer_dispatch u ip mi mti mte a1 a2 a3 a4 a5 a6 a7 a8
  have h1 : ∃ i, dispatchInterrupt .User
      { t with regs := t.regs.insert .minstret_increment true } =
        .ok (some (i, .Machine)) { t with regs := t.regs.insert .minstret_increment true } := by
    refine d _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [Std.ExtDHashMap.get?_insert, priv, misa, mideleg, mip, mie, meip, seip, mstatus]
  obtain ⟨i, hi⟩ := h1
  refine ⟨?w, ?run, ?facts⟩
  case run =>
    sail_eval frozen[LeanRV64D.Functions.dispatchInterrupt]
      [*, direct, hartSupports, Functions.not]
    all_goals rfl
  case facts =>
    refine ⟨by simp [Std.ExtDHashMap.get?_insert], ?_⟩
    simp [Std.ExtDHashMap.get?_insert]
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', trapCause_is_interrupt,
      bool_to_bit, bool_bit_forwards, BitVec.getLsbD_or, BitVec.getLsbD_and]

end Restricted
