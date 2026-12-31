/- The way from an instruction to memory, by hand: every store passes a PMP check first. -/
import Restricted.Manual
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

/-- The `w` bytes from `a` are inside the window, when the window is watched. -/
def InWindow [Scope] (a : physaddr) (w : Nat) : Prop :=
  match a with
  | .Physaddr x => Scope.on = true → Scope.lo ≤ x.toNat ∧ x.toNat + w ≤ Scope.hi

variable [Scope]

/- Bytes. -/

theorem K_writeByte {s0 : St} (a : Nat) (v : BitVec 8)
    (h : Scope.on = true → Scope.lo ≤ a ∧ a < Scope.hi) :
    K s0 (PreSail.writeByte a v : SailM PUnit) := by
  intro s hs
  refine ⟨⟨hs.regs, hs.mstatus, fun x hx => ?_⟩, trivial⟩
  change (s.mem.insert a v)[x]? = _
  have : a ≠ x := by
    have := h hx.1
    omega
  rw [Std.ExtHashMap.getElem?_insert]
  simp [this]
  exact hs.mem x hx

theorem K_forMem {α} {s0 : St} (l : List α) (f : α → SailM PUnit) (h : ∀ a ∈ l, K s0 (f a)) :
    K s0 (l.forM f) := by
  induction l with
  | nil => exact KM.pure (m := SailM) trivial
  | cons a l ih =>
    exact KM.bind (m := SailM) (h a (by simp))
      (fun _ _ => ih (fun b hb => h b (by simp [hb])))

theorem K_writeBytes {s0 : St} {n : Nat} (a : Nat) (v : BitVec (8 * n))
    (h : Scope.on = true → Scope.lo ≤ a ∧ a + n ≤ Scope.hi) :
    K s0 (PreSail.writeBytes a v : SailM Bool) := by
  unfold PreSail.writeBytes
  refine KM.bind (m := SailM) (K_forMem _ _ (fun p hp => ?_))
    (fun _ _ => KM.pure (m := SailM) trivial)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
  refine K_writeByte _ _ (fun on => ?_)
  have := h on
  have := i.isLt
  omega

set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.checked_mem_write

theorem clz_le_nat {w : Nat} (v : BitVec w) : v.clz.toNat ≤ w := by
  have := BitVec.clz_le (x := v)
  rw [BitVec.le_def] at this
  refine Nat.le_trans this ?_
  simp [Nat.mod_le]

/- The check, and what is known after it. -/

theorem K_throw_bind {ε α β} [Post ε] [Post β] {s0 : St} (e : ε) (h : Post.P e)
    (f : α → SailME ε β) : K s0 ((SailME.throw e : SailME ε α) >>= f) := by
  intro s hs
  exact K_throwE (α := β) e h s hs

theorem K_pmp [HooksOk] {s0 : St} (h0 : Start s0) {β} [Post β] (a : physaddr) (w : Nat)
    (acc : MemoryAccessType mem_payload) (p : Privilege) (below : Scope.on = true → p ≠ .Machine)
    (small : Small w) (g : Option ExceptionType → SailM β) (no : ∀ e, K s0 (g (some e)))
    (yes : InWindow a w → K s0 (g none)) : K s0 (pmpCheck a w acc p >>= g) := by
  intro s hs
  have k := keeps.LeanRV64D.Functions.pmpCheck h0 a w acc p s hs
  change match (EStateM.bind (pmpCheck a w acc p) g) s with | .ok _ _ => _ | .error _ _ => _
  unfold EStateM.bind
  cases e : pmpCheck a w acc p s with
  | error er t => rw [e] at k; exact k
  | ok r t =>
    rw [e] at k
    cases r with
    | some x => exact no x t k.1
    | none =>
      refine yes ?_ t k.1
      cases a with
      | Physaddr x =>
        intro on
        have conf := h0.pmp on s (hs.regs _ (by simp [fixedRegs])) (hs.regs _ (by simp [fixedRegs]))
        have inside := (pmp_spec conf (below on) e).2
        unfold Inside at inside
        rw [Nat.mod_eq_of_lt small] at inside
        exact inside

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
    (small : Small w) (g : Int × Int → SailM β)
    (hg : ∀ r : Int × Int, Small r.2.toNat → K s0 (g r))
    (keep : K s0 (split_misaligned a w e sp)) : K s0 (split_misaligned a w e sp >>= g) := by
  intro s hs
  have k := keep s hs
  change match (EStateM.bind (split_misaligned a w e sp) g) s with | .ok _ _ => _ | .error _ _ => _
  unfold EStateM.bind
  cases h : split_misaligned a w e sp s with
  | error er t => rw [h] at k; exact k
  | ok r t =>
    rw [h] at k
    exact hg r (split_small _ _ _ _ _ _ _ small h) t k.1

/- The same two, where early return is possible. -/

theorem K_pmpE [HooksOk] {s0 : St} (h0 : Start s0) {ε β} [Post ε] [Post β] (a : physaddr) (w : Nat)
    (acc : MemoryAccessType mem_payload) (p : Privilege) (below : Scope.on = true → p ≠ .Machine)
    (small : Small w) (g : Option ExceptionType → SailME ε β) (no : ∀ e, K s0 (g (some e)))
    (yes : InWindow a w → K s0 (g none)) :
    K s0 ((liftM (pmpCheck a w acc p) : SailME ε _) >>= g) :=
  K_liftBind (K_pmp h0 a w acc p below small (fun r => ExceptT.run (g r)) no yes)

theorem K_splitE [HooksOk] {s0 : St} (h0 : Start s0) {ε β} [Post ε] [Post β] (a : physaddr)
    (w e : Nat) (sp : Splittability) (small : Small w) (g : Int × Int → SailME ε β)
    (hg : ∀ r : Int × Int, Small r.2.toNat → K s0 (g r)) :
    K s0 ((liftM (split_misaligned a w e sp) : SailME ε _) >>= g) :=
  K_liftBind (K_split a w e sp small (fun r => ExceptT.run (g r)) hg
    (keeps.LeanRV64D.Functions.split_misaligned h0 a w e sp))

/- The write. -/

theorem K_write_ram [HooksOk] {s0 : St} (h0 : Start s0) (wk : write_kind) (a : physaddr) (w : Nat)
    (data : BitVec (8 * w)) (meta' : Unit) (inside : InWindow a w) :
    K s0 (write_ram wk a w data meta') := by
  unfold write_ram
  cases a with
  | Physaddr x =>
    dsimp only
    simp only [bind_assoc, pure_bind]
    refine KM.bind (m := SailM) ?_ (fun ak _ => ?_)
    · cases wk
      all_goals first
        | exact KM.pure (m := SailM) trivial
        | exact keeps.LeanRV64D.Functions.internal_error h0 _ _ _
    refine KM.bind (m := SailM) ?_ (fun r _ => ?_)
    · change K s0 (PreSail.writeBytes x.toNat data >>= fun b => pure (Ok (some b)))
      exact KM.bind (m := SailM) (K_writeBytes _ _ (by simpa [InWindow] using inside))
        (fun _ _ => KM.pure (m := SailM) trivial)
    · cases r <;> exact KM.pure (m := SailM) trivial

set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.checked_mem_write [HooksOk] {s0 : St} (h0 : Start s0)
    (a : physaddr) (w : Nat) (data : BitVec (8 * w)) (acc : MemoryAccessType mem_payload)
    (pbmt : page_based_mem_type) (p : Privilege) (meta' : Unit) (aq rl con : Bool)
    (below : Scope.on = true → p ≠ .Machine) (small : Small w) :
    K s0 (checked_mem_write a w data acc pbmt p meta' aq rl con) := by
  unfold _root_.LeanRV64D.Functions.checked_mem_write
  repeat' first
    | (rw [bind_assoc]; refine K_pmpE h0 _ _ _ _ below (by assumption) _
        (fun _ => ?_) (fun _ => ?_))
    | refine K_splitE h0 _ _ _ _ small _ (fun _ _ => ?_)
    | refine K_throw_bind _ ?_ _
    | exact K_lift (K_write_ram h0 _ _ _ _ _ (by assumption))
    | keeps_step
    | apply K_untilFuelM (m := SailME (Result Bool (physaddr × ExceptionType))) (α := Bool × Nat × Bool)
    | dsimp only

set_option maxHeartbeats 0 in
keeps_closure LeanRV64D.Functions.effectivePrivilege

/-- With MPRV off, the privilege a data access is checked against is the current one. -/
theorem K_effPriv [HooksOk] {s0 : St} (h0 : Start s0) {β} [Post β]
    (acc : MemoryAccessType mem_payload) (g : Privilege → SailM β)
    (hg : ∀ ep, (Scope.on = true → ep ≠ .Machine) → K s0 (g ep)) :
    K s0 ((readReg .mstatus : SailM _) >>= fun m => (readReg .cur_privilege : SailM _) >>= fun p =>
      effectivePrivilege acc m p >>= g) := by
  by_cases on : Scope.on = true
  case neg =>
    refine KM.bind (m := SailM) (K_readReg .mstatus (fun _ => trivial)) (fun m _ => ?_)
    refine K_readPriv h0.user _ ?_
    exact KM.bind (m := SailM) (keeps.LeanRV64D.Functions.effectivePrivilege h0 _ _ _)
      (fun ep _ => hg ep (fun h => absurd h on))
  intro s hs
  have user : s.regs.get? .cur_privilege = some .User :=
    (hs.regs _ (by simp [fixedRegs])).trans h0.user
  cases hm : s.regs.get? .mstatus with
  | none =>
    simp only [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
      EStateM.get, hm]
    exact hs
  | some m =>
    have off : _get_Mstatus_MPRV m = 0#1 :=
      (h0.move user hs.mstatus (hs.regs _ (by simp [fixedRegs]))
        (hs.regs _ (by simp [fixedRegs]))).mprv on m hm
    have eff : effectivePrivilege acc m .User = pure .User := by
      unfold effectivePrivilege
      simp [off]
    have run : ((readReg .mstatus : SailM _) >>= fun m =>
        (readReg .cur_privilege : SailM _) >>= fun p => effectivePrivilege acc m p >>= g) s
        = g .User s := by
      simp only [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
        EStateM.get, hm, user, pure, EStateM.pure, eff]
    exact K_at hs run (hg .User (fun _ => by simp))

/- Up from there. -/

macro "writes" : tactic => `(tactic| (keeps; all_goals keeps_step))

section
variable [HooksOk] {s0 : St} (h0 : Start s0)
include h0

theorem keeps.LeanRV64D.Functions.mem_write_value_priv_meta (a : physaddr) (w : Nat)
    (v : BitVec (8 * w)) (acc : MemoryAccessType mem_payload) (pbmt : page_based_mem_type)
    (p : Privilege) (meta' : Unit) (aq rl con : Bool)
    (below : Scope.on = true → p ≠ .Machine) (small : Small w) :
    K s0 (_root_.LeanRV64D.Functions.mem_write_value_priv_meta a w v acc pbmt p meta' aq rl con) := by
  unfold _root_.LeanRV64D.Functions.mem_write_value_priv_meta; writes

theorem keeps.LeanRV64D.Functions.mem_write_value_priv (a : physaddr) (w : Nat)
    (v : BitVec (8 * w)) (p : Privilege) (acc : MemoryAccessType mem_payload)
    (pbmt : page_based_mem_type) (aq rl con : Bool)
    (below : Scope.on = true → p ≠ .Machine) (small : Small w) :
    K s0 (_root_.LeanRV64D.Functions.mem_write_value_priv a w v p acc pbmt aq rl con) := by
  unfold _root_.LeanRV64D.Functions.mem_write_value_priv; writes

theorem keeps.LeanRV64D.Functions.mem_write_value_meta (a : physaddr) (w : Nat)
    (v : BitVec (8 * w)) (acc : MemoryAccessType mem_payload) (pbmt : page_based_mem_type)
    (meta' : Unit) (aq rl con : Bool) (small : Small w) :
    K s0 (_root_.LeanRV64D.Functions.mem_write_value_meta a w v acc pbmt meta' aq rl con) := by
  unfold _root_.LeanRV64D.Functions.mem_write_value_meta
  refine K_effPriv h0 _ _ (fun ep below => ?_)
  writes

theorem keeps.LeanRV64D.Functions.mem_write_value (a : physaddr) (w : Nat)
    (v : BitVec (8 * w)) (acc : MemoryAccessType mem_payload) (pbmt : page_based_mem_type)
    (aq rl con : Bool) (small : Small w) :
    K s0 (_root_.LeanRV64D.Functions.mem_write_value a w v acc pbmt aq rl con) := by
  unfold _root_.LeanRV64D.Functions.mem_write_value; writes

theorem keeps.LeanRV64D.Functions.write_pte (a : physaddr) (n : Nat) (pte : BitVec (n * 8))
    (small : Small n) : K s0 (_root_.LeanRV64D.Functions.write_pte a n pte) := by
  unfold _root_.LeanRV64D.Functions.write_pte
  exact keeps.LeanRV64D.Functions.mem_write_value_priv h0 _ _ _ _ _ _ _ _ _
    (fun _ h => nomatch h) small

end

set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.update_and_write_pte

set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.update_and_write_pte [HooksOk] {s0 : St} (h0 : Start s0)
    (a : physaddr) (n : Nat) (pte : BitVec (n * 8)) (acc : MemoryAccessType mem_payload)
    (small : Small n) : K s0 (_root_.LeanRV64D.Functions.update_and_write_pte a n pte acc) := by
  unfold _root_.LeanRV64D.Functions.update_and_write_pte; writes

set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.translate_TLB_hit
set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.translate_TLB_miss

set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.translate_TLB_hit [HooksOk] {s0 : St} (h0 : Start s0)
    (sv : Nat) (asid : BitVec 16) (vpn : BitVec (sv - 12)) (acc : MemoryAccessType mem_payload)
    (p : Privilege) (mxr sum : Bool) (ext : Unit) (i : Nat) (ent : TLB_Entry) :
    K s0 (_root_.LeanRV64D.Functions.translate_TLB_hit sv asid vpn acc p mxr sum ext i ent) := by
  unfold _root_.LeanRV64D.Functions.translate_TLB_hit; writes

set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.translate_TLB_miss [HooksOk] {s0 : St} (h0 : Start s0)
    (sv : Nat) (asid : BitVec 16) (base : BitVec (if (sv = 32 : Bool) then 22 else 44))
    (vpn : BitVec (sv - 12)) (acc : MemoryAccessType mem_payload) (p : Privilege) (mxr sum : Bool)
    (ext : Unit) :
    K s0 (_root_.LeanRV64D.Functions.translate_TLB_miss sv asid base vpn acc p mxr sum ext) := by
  unfold _root_.LeanRV64D.Functions.translate_TLB_miss; writes

set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.translate_and_write_value

set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.translate_and_write_value [HooksOk] {s0 : St} (h0 : Start s0)
    (va : virtaddr) (w : Nat) (v : BitVec (8 * w)) (acc : MemoryAccessType mem_payload)
    (aq rl res : Bool) (small : Small w) :
    K s0 (_root_.LeanRV64D.Functions.translate_and_write_value va w v acc aq rl res) := by
  unfold _root_.LeanRV64D.Functions.translate_and_write_value; writes

set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.vmem_write_addr
set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.vmem_write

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
    (keep : K s0 (split_on_page_boundary a w)) : K s0 (split_on_page_boundary a w >>= g) := by
  intro s hs
  have k := keep s hs
  change match (EStateM.bind (split_on_page_boundary a w) g) s with
    | .ok _ _ => _ | .error _ _ => _
  unfold EStateM.bind
  cases h : split_on_page_boundary a w s with
  | error er t => rw [h] at k; exact k
  | ok r t =>
    rw [h] at k
    have sm := page_small a w s t r small h
    exact hg r sm.1 sm.2 t k.1

theorem K_pageE [HooksOk] {s0 : St} (h0 : Start s0) {ε β} [Post ε] [Post β] (a : BitVec 64)
    (w : Nat) (small : Small w) (g : Int × Int → SailME ε β)
    (hg : ∀ r : Int × Int, Small r.1.toNat → Small r.2.toNat → K s0 (g r)) :
    K s0 ((liftM (split_on_page_boundary a w) : SailME ε _) >>= g) :=
  K_liftBind (K_page a w small (fun r => ExceptT.run (g r)) hg
    (keeps.LeanRV64D.Functions.split_on_page_boundary h0 a w))

set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.vmem_write_addr [HooksOk] {s0 : St} (h0 : Start s0)
    (va : virtaddr) (w : Nat) (data : BitVec (8 * w)) (acc : MemoryAccessType mem_payload)
    (aq rl res : Bool) (small : Small w) :
    K s0 (_root_.LeanRV64D.Functions.vmem_write_addr va w data acc aq rl res) := by
  unfold _root_.LeanRV64D.Functions.vmem_write_addr
  repeat' first
    | refine K_pageE h0 _ _ small _ (fun _ _ _ => ?_)
    | refine K_throw_bind _ ?_ _
    | keeps_step

theorem keeps.LeanRV64D.Functions.vmem_write [HooksOk] {s0 : St} (h0 : Start s0)
    (rs : regidx) (off : BitVec 64) (w : Nat) (data : BitVec (8 * w))
    (acc : MemoryAccessType mem_payload) (aq rl res : Bool) (small : Small w) :
    K s0 (_root_.LeanRV64D.Functions.vmem_write rs off w data acc aq rl res) := by
  unfold _root_.LeanRV64D.Functions.vmem_write; writes

end Restricted
