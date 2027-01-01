/- The way from an instruction to memory, by hand: every store passes a PMP check first. -/
import Restricted.Manual
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

variable [Scope]

/- Bytes. -/

theorem K_writeByte {s0 : St} (a : Nat) (v : BitVec 8)
    (h : Scope.on = true → Scope.lo ≤ a ∧ a < Scope.hi) :
    K s0 (PreSail.writeByte a v : SailM PUnit) := by
  refine ⟨fun s hs => ?_, fun _ s t _ ag => ?_⟩
  case refine_2 =>
    refine ⟨rfl, ag.regs, ag.choice, ag.tags, ag.cycles, ag.output, fun x l u => ?_⟩
    change (s.mem.insert a v)[x]? = (t.mem.insert a v)[x]?
    rw [Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.getElem?_insert, ag.mem x l u]
  refine ⟨⟨hs.regs, hs.mstatus, fun x hx => ?_, fun d => hs.mem.2.1 d, hs.mem.2.2.1,
    fun x h' => ?_⟩, trivial⟩
  rotate_left
  · change ((s.mem.insert a v)[x]?).isSome = true
    rw [Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · exact hs.mem.2.2.2 x h'
  change (s.mem.insert a v)[x]? = _
  have : a ≠ x := by
    have := h hx.1
    omega
  rw [Std.ExtHashMap.getElem?_insert]
  simp [this]
  exact hs.mem.1 x hx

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
    | (rw [bind_assoc]; refine K_pmpE h0 _ _ _ _ below _ (fun _ => ?_) (fun _ => ?_))
    | refine K_splitE h0 _ _ _ _ _ (fun _ _ => ?_)
    | refine K_throw_bind _ ?_ _
    | exact K_lift (K_write_ram h0 _ _ _ _ _
        ((by assumption : _ → InWindow _ _) ((by assumption : Small _ → Small _) small)))
    | exact K_lift (keeps.LeanRV64D.Functions.mmio_write h0 _ _ _ (fun _ =>
        (by assumption : _ → InWindow _ _) ((by assumption : Small _ → Small _) small)))
    | keeps_step
    | apply K_untilFuelM (m := SailME (Result Bool (physaddr × ExceptionType))) (α := Bool × Nat × Bool)
    | dsimp only

/- Up from there. -/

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

set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.translate_and_read_value

set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.translate_and_read_value [HooksOk] {s0 : St} (h0 : Start s0)
    (va : virtaddr) (w : Nat) (acc : MemoryAccessType mem_payload) (aq rl res : Bool)
    (small : Small w) :
    K s0 (_root_.LeanRV64D.Functions.translate_and_read_value va w acc aq rl res) := by
  unfold _root_.LeanRV64D.Functions.translate_and_read_value; writes

set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.vmem_read_addr
set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.vmem_read

set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.vmem_read_addr [HooksOk] {s0 : St} (h0 : Start s0)
    (va : virtaddr) (w : Nat) (acc : MemoryAccessType mem_payload) (aq rl res : Bool)
    (small : Small w) :
    K s0 (_root_.LeanRV64D.Functions.vmem_read_addr va w acc aq rl res) := by
  unfold _root_.LeanRV64D.Functions.vmem_read_addr
  repeat' first
    | refine K_pageE h0 _ _ small _ (fun _ _ _ => ?_)
    | refine K_throw_bind _ ?_ _
    | keeps_step

theorem keeps.LeanRV64D.Functions.vmem_read [HooksOk] {s0 : St} (h0 : Start s0)
    (rs : regidx) (off : BitVec 64) (w : Nat) (acc : MemoryAccessType mem_payload)
    (aq rl res : Bool) (small : Small w) :
    K s0 (_root_.LeanRV64D.Functions.vmem_read rs off w acc aq rl res) := by
  unfold _root_.LeanRV64D.Functions.vmem_read; writes

end Restricted
