/- Every monadic function `execute` can reach. -/
import Restricted.Writes
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.execute_Make_instruction_F

/- Too big for the generator in one piece: one constructor at a time. -/
set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.execute_Make_instruction_F [Scope] [HooksOk] {s0 : St}
    (h0 : Start s0) (i : instruction_F) :
    K s0 (_root_.LeanRV64D.Functions.execute_Make_instruction_F i) := by
  unfold _root_.LeanRV64D.Functions.execute_Make_instruction_F
  cases i
  all_goals dsimp only
  all_goals keeps

set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.execute_Make_instruction_S

/-- With User shadow stacks off, the model's view of `senvcfg` has SSE = 0. -/
theorem sse_off [Scope] {s0 s t : St} {v : BitVec 64} (h0 : Start s0) (par : Scope.par = true)
    (hs : Same s0 s) (run : read_senvcfg () s = .ok v t) : _get_SEnvcfg_SSE v = 0#1 := by
  unfold read_senvcfg at run
  obtain ⟨a, s1, r1, run⟩ := bind_ok run
  obtain ⟨b, s2, r2, run⟩ := bind_ok run
  obtain ⟨c, s3, r3, run⟩ := bind_ok run
  obtain ⟨rfl, ha⟩ := readReg_ok r1
  obtain ⟨rfl, _⟩ := readReg_ok r2
  obtain ⟨rfl, hc⟩ := readReg_ok r3
  cases ha.symm.trans hc
  cases run
  have off := h0.sse par a ((hs.regs _ (by simp [fixedRegs])).symm.trans ha)
  rw [off]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 := by omega
  subst this
  simp [_get_SEnvcfg_SSE, _update_SEnvcfg_SSE, Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange,
    Sail.BitVec.updateSubrange']

/- By hand: the shadow stack swap reads memory before it asserts its width. When reading is
watched, User shadow stacks are off and it stops at the privilege check. -/
set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.execute_Make_instruction_S [Scope] [HooksOk] {s0 : St}
    (h0 : Start s0) (i : instruction_S) :
    K s0 (_root_.LeanRV64D.Functions.execute_Make_instruction_S i) := by
  unfold _root_.LeanRV64D.Functions.execute_Make_instruction_S
  cases i
  case SSAMOSWAP a =>
    by_cases par : Scope.par = true
    · obtain ⟨aq, rl, rs2, rs1, width, rd⟩ := a
      dsimp only
      simp only [bind_assoc]
      apply K_run
      refine K_readPrivE h0.user _ ?_
      dsimp only
      simp only [bind_assoc]
      refine KM.bind (K_lift (keeps.LeanRV64D.Functions.currentlyEnabled h0 _)) (fun on _ => ?_)
      cases on
      · have e : (pure (Functions.not false) <||> (do
            let v ← (liftM (_root_.LeanRV64D.Functions.read_senvcfg ()) : SailME ExecutionResult _)
            pure (_get_SEnvcfg_SSE v == 0#1)) : SailME ExecutionResult Bool) = pure true := by
          simp [orM, ToBool.toBool, Functions.not]
        rw [e, pure_bind]
        simp only [ite_true, bind_assoc]
        exact K_throw_bind _ (by intro _ _ _ q; cases q) _
      · have e : (pure (Functions.not true) <||> (do
            let v ← (liftM (_root_.LeanRV64D.Functions.read_senvcfg ()) : SailME ExecutionResult _)
            pure (_get_SEnvcfg_SSE v == 0#1)) : SailME ExecutionResult Bool) = (do
            let v ← (liftM (_root_.LeanRV64D.Functions.read_senvcfg ()) : SailME ExecutionResult _)
            pure (_get_SEnvcfg_SSE v == 0#1)) := by
          simp [orM, ToBool.toBool, Functions.not]
        rw [e]
        simp only [bind_assoc, pure_bind]
        refine K_liftBind (bind_fact (fun v => _get_SEnvcfg_SSE v = 0#1)
          (keeps.LeanRV64D.Functions.read_senvcfg h0 _)
          (fun v s t hs run => sse_off h0 par hs run) (fun v _ off => ?_))
        have yes : (_get_SEnvcfg_SSE v == 0#1) = true := by rw [off]; rfl
        simp only [yes, ite_true, bind_assoc]
        exact K_throw_bind _ (by intro _ _ _ q; cases q) _
    · dsimp only
      repeat' first
        | refine K_throw_bind _ ?_ _
        | keeps_step
  all_goals dsimp only
  all_goals
    repeat' first
      | refine K_throw_bind _ ?_ _
      | keeps_step

set_option maxHeartbeats 0 in
keeps_closure LeanRV64D.Functions.execute

end Restricted
