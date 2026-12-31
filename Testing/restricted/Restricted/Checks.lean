/- The facts every access to memory rests on: what the PMP check, the splitting and the
privilege say. -/
import Restricted.Mutual
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

/-- The `w` bytes from `a` are inside the window, when the window is watched. -/
def InWindow [Scope] (a : physaddr) (w : Nat) : Prop :=
  match a with
  | .Physaddr x => Scope.on = true → Scope.lo ≤ x.toNat ∧ x.toNat + w ≤ Scope.hi

variable [Scope]

set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.checked_mem_write

variable [Scope]

theorem clz_le_nat {w : Nat} (v : BitVec w) : v.clz.toNat ≤ w := by
  have := BitVec.clz_le (x := v)
  rw [BitVec.le_def] at this
  refine Nat.le_trans this ?_
  simp [Nat.mod_le]

/- The check, and what is known after it. -/

theorem K_throw_bind {ε α β} [Post ε] [Post β] {s0 : St} (e : ε) (h : Post.P e)
    (f : α → SailME ε β) : K s0 ((SailME.throw e : SailME ε α) >>= f) :=
  K_throwE (α := β) e h

theorem K_pmp [HooksOk] {s0 : St} (h0 : Start s0) {β} [Post β] (a : physaddr) (w : Nat)
    (acc : MemoryAccessType mem_payload) (p : Privilege) (below : Scope.on = true → p ≠ .Machine)
    (g : Option ExceptionType → SailM β) (no : ∀ e, K s0 (g (some e)))
    (yes : (Small w → InWindow a w) → K s0 (g none)) : K s0 (pmpCheck a w acc p >>= g) := by
  refine bind_fact (fun r => r = none → Small w → InWindow a w)
    (keeps.LeanRV64D.Functions.pmpCheck h0 a w acc p) (fun r s t hs e q => ?_) (fun r _ q => ?_)
  · intro small
    subst q
    cases a with
    | Physaddr x =>
      intro on
      have conf := h0.pmp on s (hs.regs _ (by simp [fixedRegs])) (hs.regs _ (by simp [fixedRegs]))
      have inside := (pmp_spec conf (below on) e).2
      unfold Inside at inside
      rw [Nat.mod_eq_of_lt small] at inside
      exact inside
  · cases r with
    | some x => exact no x
    | none => exact yes (q rfl)

theorem split_small (a : physaddr) (w e : Nat) (sp : Splittability) (s t : St) (r : Int × Int)
    (small : Small w) (h : split_misaligned a w e sp s = .ok r t) : Small r.2.toNat := by
  unfold split_misaligned at h
  cases a with
  | Physaddr x =>
    dsimp only at h
    split at h
    · cases h; simpa using small
    · have bytewise : sys_misaligned_byte_by_byte = false := by decide
      simp only [bytewise, Bool.false_eq_true, ite_false] at h
      unfold split_access at h
      dsimp only at h
      obtain ⟨_, s1, _, h⟩ := bind_ok h
      cases h
      have twelve : BitVec.countTrailingZeros (to_bits (l := 12 + 1) w) ≤ 13 :=
        clz_le_nat _
      have le : min (BitVec.countTrailingZeros x) (BitVec.countTrailingZeros (to_bits (l := 12 + 1) w))
          ≤ 13 := Nat.le_trans (Nat.min_le_right _ _) twelve
      have : ∀ k, k ≤ 13 → Small ((2 : Int) ^ k).toNat := by
        intro k hk
        unfold Small
        have := Nat.pow_le_pow_right (n := 2) (by omega) hk
        rw [show ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) by simp, Int.toNat_natCast]
        omega
      exact this _ (by omega)

theorem K_split {s0 : St} {β} [Post β] (a : physaddr) (w e : Nat) (sp : Splittability)
    (g : Int × Int → SailM β)
    (hg : ∀ r : Int × Int, (Small w → Small r.2.toNat) → K s0 (g r))
    (keep : K s0 (split_misaligned a w e sp)) : K s0 (split_misaligned a w e sp >>= g) :=
  bind_fact (fun r => Small w → Small r.2.toNat) keep
    (fun r s t _ h small => split_small _ _ _ _ _ _ _ small h) (fun r _ q => hg r q)

/- The same two, where early return is possible. -/

theorem K_pmpE [HooksOk] {s0 : St} (h0 : Start s0) {ε β} [Post ε] [Post β] (a : physaddr) (w : Nat)
    (acc : MemoryAccessType mem_payload) (p : Privilege) (below : Scope.on = true → p ≠ .Machine)
    (g : Option ExceptionType → SailME ε β) (no : ∀ e, K s0 (g (some e)))
    (yes : (Small w → InWindow a w) → K s0 (g none)) :
    K s0 ((liftM (pmpCheck a w acc p) : SailME ε _) >>= g) :=
  K_liftBind (K_pmp h0 a w acc p below (fun r => ExceptT.run (g r)) no yes)

theorem K_splitE [HooksOk] {s0 : St} (h0 : Start s0) {ε β} [Post ε] [Post β] (a : physaddr)
    (w e : Nat) (sp : Splittability) (g : Int × Int → SailME ε β)
    (hg : ∀ r : Int × Int, (Small w → Small r.2.toNat) → K s0 (g r)) :
    K s0 ((liftM (split_misaligned a w e sp) : SailME ε _) >>= g) :=
  K_liftBind (K_split a w e sp (fun r => ExceptT.run (g r)) hg
    (keeps.LeanRV64D.Functions.split_misaligned h0 a w e sp))

set_option maxHeartbeats 0 in
keeps_closure LeanRV64D.Functions.effectivePrivilege

/-- With MPRV off, the privilege a data access is checked against is the current one. -/
theorem K_effPriv [HooksOk] {s0 : St} (h0 : Start s0) {β} [Post β]
    (acc : MemoryAccessType mem_payload) (g : Privilege → SailM β)
    (hg : ∀ ep, (Scope.on = true → ep ≠ .Machine) → K s0 (g ep)) :
    K s0 ((readReg .mstatus : SailM _) >>= fun m => (readReg .cur_privilege : SailM _) >>= fun p =>
      effectivePrivilege acc m p >>= g) := by
  refine bind_fact (fun m => Scope.on = true → _get_Mstatus_MPRV m = 0#1)
    (K_readReg .mstatus (fun _ => trivial)) (fun m s t hs e on => ?_) (fun m _ off => ?_)
  · have user : s.regs.get? .cur_privilege = some .User :=
      (hs.regs _ (by simp [fixedRegs])).trans h0.user
    have eq := (readReg_ok e)
    exact (h0.move user hs.mstatus (hs.regs _ (by simp [fixedRegs]))
      (hs.regs _ (by simp [fixedRegs])) (hs.regs _ (by simp [fixedRegs]))).mprv on m eq.2
  refine K_readPriv h0.user _ ?_
  by_cases on : Scope.on = true
  · have eff : effectivePrivilege acc m .User = pure .User := by
      unfold effectivePrivilege
      simp [off on]
    rw [eff, pure_bind]
    exact hg .User (fun _ => by simp)
  · exact KM.bind (m := SailM) (keeps.LeanRV64D.Functions.effectivePrivilege h0 _ _ _)
      (fun ep _ => hg ep (fun h => absurd h on))

set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.split_on_page_boundary
set_option maxHeartbeats 0 in
keeps_closure LeanRV64D.Functions.split_on_page_boundary

theorem page_small (a : BitVec 64) (w : Nat) (s t : St) (r : Int × Int) (small : Small w)
    (h : split_on_page_boundary a w s = .ok r t) : Small r.1.toNat ∧ Small r.2.toNat := by
  unfold split_on_page_boundary at h
  dsimp only at h
  split at h
  · cases h
    refine ⟨by simpa using small, ?_⟩
    unfold Small
    simp
  · obtain ⟨_, _, k, h⟩ := bind_ok h
    have less := (assert_ok k).1
    cases h
    simp only [decide_eq_true_eq] at less
    have low : 0 ≤ BitVec.toNatInt (Sail.BitVec.extractLsb a ((3 : Int) - 1).toNat 0) ∧ BitVec.toNatInt (Sail.BitVec.extractLsb a ((3 : Int) - 1).toNat 0) < 8 :=
      ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (BitVec.isLt _)⟩
    have eight : ((2 : Int) ^ (3 : Int)) = 8 := by decide
    rw [eight] at less ⊢
    unfold Small at small ⊢
    dsimp only
    omega

theorem K_page {s0 : St} {β} [Post β] (a : BitVec 64) (w : Nat) (small : Small w)
    (g : Int × Int → SailM β) (hg : ∀ r : Int × Int, Small r.1.toNat → Small r.2.toNat → K s0 (g r))
    (keep : K s0 (split_on_page_boundary a w)) : K s0 (split_on_page_boundary a w >>= g) :=
  bind_fact (fun r => Small r.1.toNat ∧ Small r.2.toNat) keep
    (fun r s t _ h => page_small a w s t r small h) (fun r _ q => hg r q.1 q.2)

theorem K_pageE [HooksOk] {s0 : St} (h0 : Start s0) {ε β} [Post ε] [Post β] (a : BitVec 64)
    (w : Nat) (small : Small w) (g : Int × Int → SailME ε β)
    (hg : ∀ r : Int × Int, Small r.1.toNat → Small r.2.toNat → K s0 (g r)) :
    K s0 ((liftM (split_on_page_boundary a w) : SailME ε _) >>= g) :=
  K_liftBind (K_page a w small (fun r => ExceptT.run (g r)) hg
    (keeps.LeanRV64D.Functions.split_on_page_boundary h0 a w))

macro "writes" : tactic => `(tactic| (keeps; all_goals keeps_step))

end Restricted
