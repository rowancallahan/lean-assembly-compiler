/- Memory, code and PMP facts for the run of box.S, and the run lemmas for loads, stores and
the writes of two registers. -/
import Restricted.WayRun
import Restricted.BoxCode
import Restricted.Ready
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted
open Proven (xval xset storeBytes le8)


/-- `mem` after `sd` of `v` at `a`. -/
@[irreducible] def put8 (m : Bytes) (a : Nat) (v : BitVec 64) : Bytes := storeBytes m a (le8 v)

theorem get_put8 (m : Bytes) (a k : Nat) (v : BitVec 64) :
    (put8 m a v)[k]? = if a ≤ k ∧ k < a + 8 then some (v.extractLsb' (8 * (k - a)) 8) else m[k]? := by
  unfold put8
  rw [Proven.storeBytes_le8]
  by_cases h : a ≤ k ∧ k < a + 8
  · rw [if_pos h]
    obtain ⟨d, rfl⟩ : ∃ d, k = a + d := ⟨k - a, by omega⟩
    have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.getElem_insert]
  · rw [if_neg h]
    have n : ∀ d < 8, ¬ a + d = k := fun d hd e => h (by omega)
    have n0 : ¬ a = k := by simpa using n 0 (by omega)
    simp [Std.ExtHashMap.getElem?_insert, n0, n 1 (by omega), n 2 (by omega), n 3 (by omega),
      n 4 (by omega), n 5 (by omega), n 6 (by omega), n 7 (by omega)]

theorem Word.same (m : Bytes) (a : Nat) (v : BitVec 64) : Word (put8 m a v) a v := fun i hi => by
  rw [get_put8, if_pos (by omega)]; simp

theorem Word.other {m : Bytes} {a b : Nat} {v x : BitVec 64} (h : Word m a v)
    (apart : b + 8 ≤ a ∨ a + 8 ≤ b) : Word (put8 m b x) a v := fun i hi => by
  rw [get_put8, if_neg (by omega)]; exact h i hi

theorem CodeAt.other {m : Bytes} {B a : Nat} {v : BitVec 64} (h : CodeAt m B)
    (apart : a + 8 ≤ B ∨ B + 4 * boxCode.length ≤ a) : CodeAt (put8 m a v) B := fun k hk i hi => by
  rw [get_put8, if_neg (by omega)]; exact h k hk i hi

/-- Where our code may lie: in RAM, 4-aligned. -/
structure Base (B : Nat) : Prop where
  align : B % 4 = 0
  low : 0x80000000 ≤ B
  top : B + 4 * boxCode.length ≤ 0x100000000

theorem length_box : boxCode.length = 136 := by rfl

/-- The PMP is either all off, or has entry 1 open from `4*b` to `4*e` and the rest off. -/
def Gate (b e : BitVec 64) (cfg : Vector (BitVec 8) 64) (pa : Vector (BitVec 64) 64) : Prop :=
  (∀ i < 16, cfg[i]! = 0#8) ∨
  (cfg[1]! = 15#8 ∧ (∀ i < 16, i ≠ 1 → cfg[i]! = 0#8) ∧ pa[0]! = b ∧ pa[1]! = e ∧
    b.toNat < e.toNat)

/-- An access apart from `[4*b, 4*e)` passes. -/
theorem gate_free {b e cfg pa} (g : Gate b e cfg pa) (a : BitVec 64) (w : Nat)
    (acc : MemoryAccessType mem_payload) (hw : w < 2^64)
    (apart : a.toNat + w ≤ 4 * b.toNat ∨ 4 * e.toNat ≤ a.toNat) (u : St)
    (hc : u.regs.get? .pmpcfg_n = some cfg) (ha : u.regs.get? .pmpaddr_n = some pa) :
    PmpFree u a w acc := by
  rcases g with off | ⟨on, off, hb, he, lt⟩
  · exact free_off u cfg pa hc ha off a w acc
  · exact free_on u cfg pa hc ha on off b e hb he lt a w acc hw apart

/-- The `k`th word of box.S can be fetched. -/
theorem fetch_at {a : A} {B k : Nat} {b e : BitVec 64} (base : Base B) (code : CodeAt a.mem B)
    (hk : k < boxCode.length) (pc : a.pc = BitVec.ofNat 64 (B + 4 * k))
    (g : Gate b e a.cfg a.pa) (apart : B + 4 * boxCode.length ≤ 4 * b.toNat ∨ 4 * e.toNat ≤ B)
    (long : isRVC ((boxCode[k]).setWidth 16) = false)
    (timer : boxCode[k] = 0x0062b023#32 → a.x 5 = 0x2004000#64 := by
      exact fun h => absurd h (by decide)) : Fetch B a boxCode[k] := by
  have len := length_box
  have top := base.top
  have al := base.align
  have low := base.low
  have n : a.pc.toNat = B + 4 * k := by
    rw [pc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨k, hk, code, pc, rfl⟩, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, long, timer⟩
  · simpa [n] using code k hk 0 (by omega)
  · simpa [n] using code k hk 1 (by omega)
  · simpa [n] using code k hk 2 (by omega)
  · simpa [n] using code k hk 3 (by omega)
  · intro u hc ha
    exact gate_free g a.pc 4 _ (by omega) (by omega) u hc ha

/-- An 8-byte access of ours: aligned, in RAM, apart from the open region. -/
structure Spot (b e : BitVec 64) (a : BitVec 64) : Prop where
  align : a.toNat % 8 = 0
  low : 0x80000000 ≤ a.toNat
  top : a.toNat + 8 ≤ 0x100000000
  apart : a.toNat + 8 ≤ 4 * b.toNat ∨ 4 * e.toNat ≤ a.toNat

theorem Spot.data {a : A} {b e x : BitVec 64} {u : St} (p : Spot b e x) (g : Gate b e a.cfg a.pa)
    (h : Body u a) (acc : MemoryAccessType mem_payload) : Data u x acc :=
  ⟨p.align, p.low, p.top, gate_free g x 8 acc (by decide) p.apart u h.cfg h.pa⟩

section
variable {B : Nat} {s : St} {a : A} (r : Rep s a) {w : BitVec 32} (c : Fetch B a w) {i : instruction}
  (dec : ∀ u : St, Mach u a.m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
  {b e : BitVec 64} (g : Gate b e a.cfg a.pa)
include r c dec plain g

theorem run_sd (imm : BitVec 12) (r2 r1 : BitVec 5) (x : BitVec 64)
    (hx : a.x r1.toFin + imm.signExtend 64 = x) (p : Spot b e x)
    (hi : i = .Make_instruction_S (.STORE (imm, reg r2, reg r1, 8))) :
    ∃ s', Did B s s' ∧ Rep s' { a.next with mem := put8 a.mem x.toNat (a.x r2.toFin) } := by
  have rdy : RdyAt i a := fun E t1 u h _ _ => by rw [hi]; exact ⟨_, .sd imm r2 r1 x (by rw [h.x]; exact hx)
    (p.data g h _) (.inr t1) (.inr t1)⟩
  refine run1 r c dec plain rdy (fun u h _ hnpc => ?_)
  have ex := exec_sd h.mach imm r2 r1 x (by rw [h.x]; exact hx) (p.data g h _)
  rw [h.x, h.mem] at ex
  rw [hi]
  have m : storeBytes a.mem x.toNat (le8 (a.x r2.toFin)) = put8 a.mem x.toNat (a.x r2.toFin) := by
    unfold put8; rfl
  rw [m] at ex
  exact ⟨_, ex, A.pc_body (h.store _), hnpc, rfl⟩

theorem run_ld (imm : BitVec 12) (r1 rd : BitVec 5) (x v : BitVec 64)
    (hx : a.x r1.toFin + imm.signExtend 64 = x) (p : Spot b e x) (word : Word a.mem x.toNat v)
    (hi : i = .Make_instruction_L (.LOAD (imm, reg r1, reg rd, false, 8))) :
    ∃ s', Did B s s' ∧ Rep s' (a.set rd v) := by
  have rdy : RdyAt i a := fun E t1 u h _ _ => by rw [hi]; exact ⟨_, .ld imm r1 rd x v (by rw [h.x]; exact hx)
    (p.data g h _) (h.mem ▸ word) (.inr t1)⟩
  refine run_gpr r c dec plain rd v (fun u h _ => ?_) rdy
  rw [hi]
  have m := h.mem
  exact exec_ld h.mach imm r1 rd x v (by rw [h.x]; exact hx) (p.data g h _)
    (by rw [m]; exact word 0 (by decide)) (by rw [m]; exact word 1 (by decide))
    (by rw [m]; exact word 2 (by decide)) (by rw [m]; exact word 3 (by decide))
    (by rw [m]; exact word 4 (by decide)) (by rw [m]; exact word 5 (by decide))
    (by rw [m]; exact word 6 (by decide)) (by rw [m]; exact word 7 (by decide))

theorem run_ld_mtime (imm : BitVec 12) (r1 rd : BitVec 5)
    (hx : a.x r1.toFin + imm.signExtend 64 = 0x200BFF8#64)
    (away : 0x200C000 ≤ 4 * b.toNat ∨ 4 * e.toNat ≤ 0x200BFF8)
    (hi : i = .Make_instruction_L (.LOAD (imm, reg r1, reg rd, false, 8)))
    (t1reg : rd = 6#5 := by rfl) (t0reg : r1 = 5#5 := by rfl) :
    ∃ s', Did B s s' ∧ Rep s' (a.set rd a.mtime) := by
  have rdy : RdyAt i a := fun E t1 u h _ _ => by rw [hi, t1reg]; exact ⟨_, .ld_mtime imm r1
    (by rw [h.x]; exact hx) (.inr t1) (gate_free g _ 8 _ (by decide) (by simp; omega) u h.cfg h.pa)
    ⟨_, h.mtime⟩ t0reg⟩
  refine run_gpr r c dec plain rd _ (fun u h _ => ?_) rdy
  rw [hi]
  exact exec_ld_mtime h.mach imm r1 rd a.mtime (by rw [h.x]; exact hx)
    (gate_free g _ 8 _ (by decide) (by simp; omega) u h.cfg h.pa) h.mtime

theorem run_sd_mtimecmp (imm : BitVec 12) (r2 r1 : BitVec 5)
    (hx : a.x r1.toFin + imm.signExtend 64 = 0x2004000#64)
    (away : 0x2004008 ≤ 4 * b.toNat ∨ 4 * e.toNat ≤ 0x2004000)
    (hi : i = .Make_instruction_S (.STORE (imm, reg r2, reg r1, 8))) :
    ∃ s' x, (_get_Minterrupts_MTI x = bool_to_bit (zopz0zIzJ_u (a.x r2.toFin) a.mtime) ∧
        x = Sail.BitVec.updateSubrange a.mip 7 7
          (bool_to_bit (zopz0zIzJ_u (a.x r2.toFin) a.mtime))) ∧
      Did B s s' ∧ Rep s' { a.next with mtimecmp := a.x r2.toFin, mip := x } := by
  have h0 := (r.1.put .minstret_increment true (by simp)).put .nextPC (BitVec.addInt a.pc 4)
    (by simp)
  have np : (next s a.pc).regs.get? .nextPC = some (BitVec.addInt a.pc 4) := by
    unfold next; simp [Std.ExtDHashMap.get?_insert]
  obtain ⟨x, ex, px⟩ := exec_sd_mtimecmp h0.mach imm r2 r1 (by rw [h0.x]; exact hx)
    (gate_free g _ 8 _ (by decide) (by simp; omega) _ h0.cfg h0.pa) ⟨_, h0.mtimecmp⟩
    ⟨_, h0.mtime⟩ h0.menvcfg
  have p0 := px a.mtime h0.mtime
  have p : _ ∧ _ := ⟨p0.1, p0.2 _ h0.mip⟩
  rw [h0.x] at ex p
  have rdy : RdyAt i a := fun E t1 u h _ _ => by rw [hi]; exact ⟨_, .sd_mtimecmp imm r2 r1
    (by rw [h.x]; exact hx) (.inr t1) (gate_free g _ 8 _ (by decide) (by simp; omega) u h.cfg h.pa)
    ⟨_, h.mtimecmp⟩ ⟨_, h.mtime⟩ h.menvcfg⟩
  obtain ⟨s', st, rp⟩ := run1_at (b := { a.next with mtimecmp := a.x r2.toFin, mip := x }) r c dec
    plain rdy ⟨_, by rw [hi]; exact ex, A.pc_body ((h0.w_mtimecmp _).w_mip x),
      by simp [Std.ExtDHashMap.get?_insert, np], by
        unfold next; simp [Std.ExtDHashMap.get?_insert]⟩
  exact ⟨s', x, p, st, rp⟩

end

section
variable {B : Nat} {s : St} {a : A} (r : Rep s a) {w : BitVec 32} (c : Fetch B a w) {i : instruction}
  (dec : ∀ u : St, Mach u a.m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
include r c dec plain

/-- `csrrw t6, mscratch, t6` -/
theorem run_swap (hi : i = .Make_instruction_C (.CSRReg (0x340#12, reg 31#5, reg 31#5, .CSRRW))) :
    ∃ s', Did B s s' ∧
      Rep s' { a.next with mscratch := a.x 31, x := upd a.x 31 a.mscratch } := by
  have rdy : RdyAt i a := fun E t1 u h _ _ =>
    by rw [hi]; exact ⟨_, .swap a.mscratch h.mscratch (.inr t1)⟩
  refine run1 r c dec plain rdy (fun u h _ hnpc => ?_)
  have ex := exec_swap h.mach a.mscratch h.mscratch
  rw [h.x] at ex
  rw [hi]
  refine ⟨_, ex, A.pc_body ((h.w_mscratch _).gpr 31 _), ?_, ?_⟩
  · rw [get_xset _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]; exact hnpc
  · rw [get_xset _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]

theorem run_cli (mpp : _get_Mstatus_MPP (a.m &&& 18446744073709551607#64) ≠ 2#2)
    (hi : i = .Make_instruction_C (.CSRImm (0x300#12, 8#5, reg 0#5, .CSRRC))) :
    ∃ s' m', m' &&& keptMask = a.m &&& keptMask ∧ Did B s s' ∧ Rep s' { a.next with m := m' } := by
  have p := (r.1.put .minstret_increment true (by simp)).put .nextPC (BitVec.addInt a.pc 4)
    (by simp)
  obtain ⟨m', ⟨q1, q2, q3, k⟩, ex⟩ := exec_cli p.mach mpp
  have rdy : RdyAt i a := fun E t1 u h _ _ => by rw [hi]; exact ⟨_, .cli mpp⟩
  obtain ⟨s', st, rp⟩ := run1_at (b := { a.next with m := m' }) r c dec plain rdy
    ⟨_, by rw [hi]; exact ex, A.pc_body (p.w_mstatus m' q1 q2 q3),
      (get_put _ _ _ _ (by decide)).trans (by simp [Std.ExtDHashMap.get?_insert]),
      get_put _ _ _ _ (by decide)⟩
  exact ⟨s', m', k, st, rp⟩

theorem run_jalr (rs1 : BitVec 5) (t : BitVec 64) (ht : a.x rs1.toFin = t) (al : t.toNat % 4 = 0)
    (hi : i = .Make_instruction_J (.JALR (0#12, reg rs1, reg 0#5))) :
    ∃ s', Did B s s' ∧ Rep s' { a with pc := t, minstret := a.minstret + 1 } := by
  have rdy : RdyAt i a := fun E t1 u h _ hnpc => by rw [hi]; exact ⟨_, .jalr 0#12 rs1 0#5 t
    (BitVec.addInt a.pc 4) (by rw [h.x, ht]; simp [sign_extend, Sail.BitVec.signExtend])
    (.inr t1) al hnpc⟩
  refine run1 (ahead := fun q => by rw [hi] at q; cases q) r c dec plain rdy (fun u h _ hnpc => ?_)
  rw [hi]
  refine ⟨_, exec_jalr h.mach rs1 t (by rw [h.x]; exact ht) al ⟨_, hnpc⟩,
    A.pc_body (h.put .nextPC t (by simp)), ?_, ?_⟩
  · simp [Std.ExtDHashMap.get?_insert]
  · exact get_put _ _ _ _ (by decide)

end

section
variable {B : Nat} {s : St} {a : A} (r : Rep s a) {w : BitVec 32} (c : Fetch B a w) {i : instruction}
  (dec : ∀ u : St, Mach u a.m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
include r c dec plain

theorem run_senvcfg (rs : BitVec 5) (hz : a.x rs.toFin = 0#64) (hi : i = csrw 0x10a#12 rs) :
    ∃ s' v, (_get_SEnvcfg_SSE v = 0#1 ∧ _get_SEnvcfg_LPE v = 0#1 ∧ v = a.senvcfg &&& senvKeep) ∧
      Did B s s' ∧ Rep s' { a.next with senvcfg := v } := by
  have p := (r.1.put .minstret_increment true (by simp)).put .nextPC (BitVec.addInt a.pc 4)
    (by simp)
  obtain ⟨v, q, ex⟩ := exec_csrw_senvcfg p.mach rs (by rw [p.x]; exact hz) ⟨_, p.senvcfg⟩
    ⟨_, p.menvcfg⟩
  have rdy : RdyAt i a := fun E t1 u h _ _ => by rw [hi]; exact ⟨_, .csrw_senvcfg rs (.inr t1) (by rw [h.x]; exact hz) ⟨_, h.senvcfg⟩ ⟨_, h.menvcfg⟩⟩
  obtain ⟨s', st, rp⟩ := run1_at (b := { a.next with senvcfg := v }) r c dec plain rdy
    ⟨_, by rw [hi]; exact ex, A.pc_body (p.w_senvcfg v),
      (get_put _ _ _ _ (by decide)).trans (by simp [Std.ExtDHashMap.get?_insert]),
      get_put _ _ _ _ (by decide)⟩
  exact ⟨s', v, ⟨q.1, q.2.1, q.2.2 _ p.senvcfg⟩, st, rp⟩

theorem run_mstatus (rs : BitVec 5) (hz : a.x rs.toFin = 0#64) (hi : i = csrw 0x300#12 rs) :
    ∃ s' v, Zeroed a.m v ∧ Did B s s' ∧ Rep s' { a.next with m := v } := by
  have p := (r.1.put .minstret_increment true (by simp)).put .nextPC (BitVec.addInt a.pc 4)
    (by simp)
  obtain ⟨v, q, ex⟩ := exec_csrw_mstatus p.mach rs (by rw [p.x]; exact hz)
  have rdy : RdyAt i a := fun E t1 u h _ _ => by rw [hi]; exact ⟨_, .csrw_mstatus rs (.inr t1) (by rw [h.x]; exact hz)⟩
  obtain ⟨s', st, rp⟩ := run1_at (b := { a.next with m := v }) r c dec plain rdy
    ⟨_, by rw [hi]; exact ex, A.pc_body (p.w_mstatus v q.mie q.mprv (q.sxl.trans p.mach.sxl)),
      (get_put _ _ _ _ (by decide)).trans (by simp [Std.ExtDHashMap.get?_insert]),
      get_put _ _ _ _ (by decide)⟩
  exact ⟨s', v, q, st, rp⟩

theorem run_mcounteren (rs : BitVec 5) (hz : a.x rs.toFin = 0#64) (hi : i = csrw 0x306#12 rs) :
    ∃ s', Did B s s' ∧ Rep s' { a.next with mcounteren := 0#32 } := by
  have rdy : RdyAt i a := fun E t1 u h _ _ => by rw [hi]; exact ⟨_, .csrw_mcounteren rs (.inr t1)
    (by rw [h.x]; exact hz) ⟨_, h.mcounteren⟩⟩
  refine run1 r c dec plain rdy (fun u h _ hnpc => ?_)
  have ex := exec_csrw_mcounteren h.mach rs (by rw [h.x]; exact hz) ⟨_, h.mcounteren⟩
  exact ⟨_, by rw [hi]; exact ex, A.pc_body (h.w_mcounteren 0#32),
    (get_put _ _ _ _ (by decide)).trans hnpc, get_put _ _ _ _ (by decide)⟩

theorem run_mie (rs : BitVec 5) (hv : a.x rs.toFin = 128#64) (hi : i = csrw 0x304#12 rs) :
    ∃ s' y, (_get_Minterrupts_MTI y = 1#1 ∧ (a.mie = 0#64 → y = 128#64) ∧
      y = (a.mie &&& mieKeep) ||| 128#64) ∧ Did B s s' ∧ Rep s' { a.next with mie := y } := by
  have h0 := (r.1.put .minstret_increment true (by simp)).put .nextPC (BitVec.addInt a.pc 4)
    (by simp)
  have np : (next s a.pc).regs.get? .nextPC = some (BitVec.addInt a.pc 4) := by
    unfold next; simp [Std.ExtDHashMap.get?_insert]
  obtain ⟨y, ex, p⟩ := exec_csrw_mie h0.mach rs (by rw [h0.x]; exact hv) h0.mach.mie
  have rdy : RdyAt i a := fun E t1 u h _ _ => by rw [hi]; exact ⟨_, .csrw_mie rs (.inr t1) (by rw [h.x]; exact hv) ⟨_, h.mie⟩⟩
  obtain ⟨s', st, rp⟩ := run1_at (b := { a.next with mie := y }) r c dec plain rdy
    ⟨_, by rw [hi]; exact ex, A.pc_body (h0.w_mie y),
      by simp [Std.ExtDHashMap.get?_insert, np], by
        unfold next; simp [Std.ExtDHashMap.get?_insert]⟩
  exact ⟨s', y, ⟨p.1, fun z => p.2.1 (h0.mie.trans (by rw [z])), p.2.2 _ h0.mie⟩, st, rp⟩

end

end Restricted
