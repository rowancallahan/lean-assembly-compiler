/- The way from memory to an instruction, by hand: every load passes a PMP check first. -/
import Restricted.Checks
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

variable [Scope]

theorem K_readByte {s0 : St} (a : Nat)
    (h : Scope.par = true → Scope.lo ≤ a ∧ a < Scope.hi) :
    K s0 (PreSail.readByte a : SailM (BitVec 8)) := by
  have k := still_readByte a
  refine K_state _ (fun s => ?_) (fun par s t ag => ?_)
  · have k := k s
    cases e : (PreSail.readByte a : SailM (BitVec 8)) s <;> rw [e] at k
    · exact ⟨k, trivial⟩
    · exact k
  · have same : s.mem[a]? = t.mem[a]? := ag.mem a (h par).1 (h par).2
    simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, Std.ExtHashMap.get?_eq_getElem?, ← same]
    cases s.mem[a]? with
    | none => exact ⟨rfl, ag⟩
    | some v => exact ⟨rfl, ag⟩

theorem K_readBytes {s0 : St} (n a : Nat)
    (h : Scope.par = true → Scope.lo ≤ a ∧ a + n ≤ Scope.hi) :
    K s0 (PreSail.readBytes n a : SailM (BitVec (8 * n) × Option Bool)) := by
  induction n using Nat.strongRecOn generalizing a with
  | _ n ih =>
    match n, ih, h with
    | 0, _, _ => exact KM.pure (m := SailM) ⟨trivial, trivial⟩
    | 1, _, h =>
      exact KM.bind (m := SailM) (K_readByte a (fun p => by have := h p; omega))
        (fun _ _ => KM.pure (m := SailM) ⟨trivial, trivial⟩)
    | k + 2, ih, h =>
      unfold PreSail.readBytes
      exact KM.bind (m := SailM) (K_readByte a (fun p => by have := h p; omega))
        (fun _ _ => KM.bind (m := SailM)
          (ih (k + 1) (by omega) _ (fun p => by have := h p; omega))
          (fun _ _ => KM.pure (m := SailM) ⟨trivial, trivial⟩))

theorem K_read_ram [HooksOk] {s0 : St} (h0 : Start s0) (rk : read_kind) (a : physaddr) (w : Nat)
    (m : Bool) (inside : Scope.par = true → InWindow a w) : K s0 (read_ram rk a w m) := by
  unfold read_ram
  cases a with
  | Physaddr x =>
    have inside : Scope.par = true → Scope.lo ≤ x.toNat ∧ x.toNat + w ≤ Scope.hi :=
      fun p => inside p (Scope.par_on p)
    dsimp only
    simp only [bind_assoc, pure_bind]
    refine KM.bind (m := SailM) ?_ (fun ak _ => ?_)
    · cases rk
      all_goals first
        | exact KM.pure (m := SailM) trivial
        | exact keeps.LeanRV64D.Functions.internal_error h0 _ _ _
    refine KM.bind (m := SailM) ?_ (fun r _ => ?_)
    · change K s0 (PreSail.readBytes w x.toNat >>= fun v => pure (Ok v))
      exact KM.bind (m := SailM) (K_readBytes _ _ inside)
        (fun _ _ => KM.pure (m := SailM) ⟨trivial, trivial⟩)
    · match r with
      | .Ok v => exact KM.pure (m := SailM) ⟨trivial, trivial⟩
      | .Err () => exact K_error _

set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.checked_mem_read

set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.checked_mem_read [HooksOk] {s0 : St} (h0 : Start s0)
    (acc : MemoryAccessType mem_payload) (pbmt : page_based_mem_type) (p : Privilege)
    (a : physaddr) (w : Nat) (aq rl res meta' : Bool)
    (below : Scope.on = true → p ≠ .Machine) (small : Scope.par = true → Small w) :
    K s0 (checked_mem_read acc pbmt p a w aq rl res meta') := by
  unfold _root_.LeanRV64D.Functions.checked_mem_read
  repeat' first
    | (rw [bind_assoc]; refine K_pmpE h0 _ _ _ _ below _ (fun _ => ?_) (fun _ => ?_))
    | refine K_splitE h0 _ _ _ _ _ (fun _ _ => ?_)
    | refine K_throw_bind _ ?_ _
    | exact K_lift (K_read_ram h0 _ _ _ _ (fun p =>
        (by assumption : _ → InWindow _ _) ((by assumption : Small _ → Small _) (small p))))
    | keeps_step
    | apply K_untilFuelM (m := SailME (Result (BitVec (8 * w) × Unit) (physaddr × ExceptionType)))
    | dsimp only

section
variable [HooksOk] {s0 : St} (h0 : Start s0)
include h0

theorem keeps.LeanRV64D.Functions.mem_read_priv_meta (acc : MemoryAccessType mem_payload)
    (pbmt : page_based_mem_type) (p : Privilege) (a : physaddr) (w : Nat) (aq rl res meta' : Bool)
    (below : Scope.on = true → p ≠ .Machine) (small : Scope.par = true → Small w) :
    K s0 (_root_.LeanRV64D.Functions.mem_read_priv_meta acc pbmt p a w aq rl res meta') := by
  unfold _root_.LeanRV64D.Functions.mem_read_priv_meta; writes

theorem keeps.LeanRV64D.Functions.mem_read_meta (acc : MemoryAccessType mem_payload)
    (pbmt : page_based_mem_type) (a : physaddr) (w : Nat) (aq rl res meta' : Bool)
    (small : Scope.par = true → Small w) :
    K s0 (_root_.LeanRV64D.Functions.mem_read_meta acc pbmt a w aq rl res meta') := by
  unfold _root_.LeanRV64D.Functions.mem_read_meta
  refine K_effPriv h0 _ _ (fun ep below => ?_)
  writes

theorem keeps.LeanRV64D.Functions.mem_read_priv (acc : MemoryAccessType mem_payload)
    (pbmt : page_based_mem_type) (p : Privilege) (a : physaddr) (w : Nat) (aq rl res : Bool)
    (below : Scope.on = true → p ≠ .Machine) (small : Scope.par = true → Small w) :
    K s0 (_root_.LeanRV64D.Functions.mem_read_priv acc pbmt p a w aq rl res) := by
  unfold _root_.LeanRV64D.Functions.mem_read_priv; writes

theorem keeps.LeanRV64D.Functions.mem_read (acc : MemoryAccessType mem_payload)
    (pbmt : page_based_mem_type) (a : physaddr) (w : Nat) (aq rl res : Bool) (small : Scope.par = true → Small w) :
    K s0 (_root_.LeanRV64D.Functions.mem_read acc pbmt a w aq rl res) := by
  unfold _root_.LeanRV64D.Functions.mem_read
  refine K_effPriv h0 _ _ (fun ep below => ?_)
  writes

theorem keeps.LeanRV64D.Functions.read_pte (a : physaddr) (n : Nat) (small : Small n) :
    K s0 (_root_.LeanRV64D.Functions.read_pte a n) := by
  unfold _root_.LeanRV64D.Functions.read_pte
  exact keeps.LeanRV64D.Functions.mem_read_priv h0 _ _ _ _ _ _ _ _
    (fun _ h => nomatch h) (fun _ => small)

end

end Restricted
