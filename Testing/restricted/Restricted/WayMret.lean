/- `mret` to User from Machine mode. -/
import Restricted.WayOps
import Restricted.Mret
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted

/-- ASSUMPTION about one of the model's four bare hooks: dropping the reservation changes no
register and no memory. (The reservation is not part of the model's state.) -/
class SilentCancel : Prop where
  cancel : ∀ u s, cancel_reservation u s = .ok () s

theorem exec_mret [SilentCancel] {u : St} {m} (h : Mach u m) (e : BitVec 64)
    (mpp : _get_Mstatus_MPP m = 0#2) (he : u.regs.get? .mepc = some e) (al : e.toNat % 2 = 0)
    (menv : u.regs.get? .menvcfg = some 0#64) (sv : BitVec 64)
    (senv : u.regs.get? .senvcfg = some sv) (lpe : _get_SEnvcfg_LPE sv = 0#1) :
    ∃ t, execute (.Make_instruction_M (.MRET ())) u = .ok (.Retire_Success ()) t ∧
      t.mem = u.mem ∧ t.regs.get? .cur_privilege = some .User ∧ t.regs.get? .nextPC = some e ∧
      (∃ m', t.regs.get? .mstatus = some m' ∧ _get_Mstatus_MPRV m' = 0#1 ∧
        m' &&& 0x0000000C00006600#64 = m &&& 0x0000000C00006600#64 ∧
        m' &&& keptMask = m &&& keptMask ∧
        ∀ m0 : BitVec 64, m = m0 &&& keptMask → m' = m ||| 0x80#64) ∧
      t.regs.get? .elp = some 0#1 ∧
      ∀ r, r ≠ .mstatus → r ≠ .cur_privilege → r ≠ .elp → r ≠ .nextPC →
        t.regs.get? r = u.regs.get? r := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.mseccfg
  have hc := SilentCancel.cancel
  have pp : _get_Mstatus_MPP (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange m 3 3
      (_get_Mstatus_MPIE m)) 7 7 1#1) = 0#2 := by
    rw [mpp_kept _ 7 7 _ (by decide), mpp_kept _ 3 3 _ (by decide), mpp]
  have user : privLevel_bits_forwards (0#2, 0#1) = (pure Privilege.User : SailM Privilege) := by rfl
  have lp : _get_SEnvcfg_LPE (_update_SEnvcfg_SSE sv 0#1) = 0#1 := by
    rw [← lpe]
    simp only [_get_SEnvcfg_LPE, _update_SEnvcfg_SSE]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have : i = 0 := by omega
    subst this
    (simp [Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange]) <;>
      (try simp (discharger := decide) [upd_elem, upd_bit])
  refine ⟨?t, ?run, ?facts⟩
  case run =>
    sail_eval [*, pp, user, lp, hartSupports, Functions.not]
    all_goals rfl
  case facts =>
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Std.ExtDHashMap.get?_insert]
    · simp [Std.ExtDHashMap.get?_insert]
      exact Proven.update0_even e (by omega)
    · refine ⟨_, by simp [Std.ExtDHashMap.get?_insert] <;> rfl, ?_, ?_, ?_, fun m0 e0 => ?_⟩
      · rw [mprv_kept _ 41 41 _ (by decide)]
        exact mprv_cleared _
      · simp (discharger := decide) only [upd_other]
      · simp (discharger := decide) only [keptMask, upd_other]
      · subst e0
        simp only [_get_Mstatus_MPIE, keptMask, Sail.BitVec.updateSubrange, Sail.BitVec.extractLsb]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp (discharger := decide) [upd_elem, upd_bit]) <;> (try rfl)
    · simp [Std.ExtDHashMap.get?_insert]
    · intro r a b c d
      simp [Std.ExtDHashMap.get?_insert, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]

end Restricted
