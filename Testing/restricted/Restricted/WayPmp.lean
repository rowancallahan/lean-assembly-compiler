/- Our own accesses pass the PMP: all entries off, or entry 1 open and the access outside it. -/
import Restricted.WayMret
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted

theorem match_off (a : physaddr) (w c pa prev : BitVec 64) (t : St) (cfg : BitVec 8)
    (off : cfg = 0#8) : pmpMatchAddr a w cfg pa prev t = .ok .PMP_NoMatch t := by
  subst off; cases a; rfl

/-- PMP registers with every one of the 16 entries off. -/
theorem free_off (s : St) (c : Vector (BitVec 8) 64) (pa : Vector (BitVec 64) 64)
    (hc : s.regs.get? .pmpcfg_n = some c) (ha : s.regs.get? .pmpaddr_n = some pa)
    (off : ∀ i < 16, c[i]! = 0#8) (a : BitVec 64) (w : Nat) (acc : MemoryAccessType mem_payload) :
    PmpFree s a w acc := by
  intro t tc ta
  have hc' := tc.trans hc; have ha' := ta.trans ha
  have o0 := off 0 (by decide); have o1 := off 1 (by decide); have o2 := off 2 (by decide)
  have o3 := off 3 (by decide); have o4 := off 4 (by decide); have o5 := off 5 (by decide)
  have o6 := off 6 (by decide); have o7 := off 7 (by decide); have o8 := off 8 (by decide)
  have o9 := off 9 (by decide); have o10 := off 10 (by decide); have o11 := off 11 (by decide)
  have o12 := off 12 (by decide); have o13 := off 13 (by decide); have o14 := off 14 (by decide)
  have o15 := off 15 (by decide)
  sail_eval [*, get_int, match_off]
  all_goals rfl

/-- Entry 1 open (`TOR`, RWX) does not match an access outside `[4*b, 4*e)`. -/
theorem match_tor (a : BitVec 64) (w : Nat) (b e : BitVec 64) (t : St)
    (lt : b.toNat < e.toNat) (hw : w < 2^64)
    (apart : a.toNat + w ≤ 4 * b.toNat ∨ 4 * e.toNat ≤ a.toNat) :
    pmpMatchAddr (.Physaddr a) (to_bits (l := 64) w) 15#8 e b t = .ok .PMP_NoMatch t := by
  have tor : pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A 15#8) = .TOR := by rfl
  have nat : ∀ v : BitVec 64, BitVec.toNatInt v = (v.toNat : Int) := fun _ => rfl
  have size : BitVec.toNatInt (to_bits (l := 64) w) = (w : Int) := by
    have e : to_bits (l := 64) w = BitVec.ofNat 64 w := by
      apply BitVec.eq_of_toNat_eq; simp [to_bits, get_slice_int]
    rw [e, nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  have no : zopz0zKzJ_u b e = false := by
    simp [zopz0zKzJ_u, nat]; omega
  have out : pmpRangeMatch (BitVec.toNatInt b * 4).toNat (BitVec.toNatInt e * 4).toNat
      (BitVec.toNatInt a).toNat (w : Int).toNat = .PMP_NoMatch := by
    unfold pmpRangeMatch
    rw [if_pos]
    simp [nat]; omega
  unfold pmpMatchAddr
  dsimp only
  rw [tor, size]
  dsimp only
  rw [no]
  exact congrArg (fun z => EStateM.Result.ok z t) out

/-- PMP registers with entry 1 open from `4*b` to `4*e` and all other entries off. -/
theorem free_on (s : St) (c : Vector (BitVec 8) 64) (pa : Vector (BitVec 64) 64)
    (hc : s.regs.get? .pmpcfg_n = some c) (ha : s.regs.get? .pmpaddr_n = some pa)
    (on : c[1]! = 15#8) (off : ∀ i < 16, i ≠ 1 → c[i]! = 0#8)
    (b e : BitVec 64) (hb : pa[0]! = b) (he : pa[1]! = e) (lt : b.toNat < e.toNat)
    (a : BitVec 64) (w : Nat) (acc : MemoryAccessType mem_payload) (hw : w < 2^64)
    (apart : a.toNat + w ≤ 4 * b.toNat ∨ 4 * e.toNat ≤ a.toNat) :
    PmpFree s a w acc := by
  intro t tc ta
  have hc' := tc.trans hc; have ha' := ta.trans ha
  have o0 := off 0 (by decide) (by decide)
  have o2 := off 2 (by decide) (by decide)
  have o3 := off 3 (by decide) (by decide)
  have o4 := off 4 (by decide) (by decide)
  have o5 := off 5 (by decide) (by decide)
  have o6 := off 6 (by decide) (by decide)
  have o7 := off 7 (by decide) (by decide)
  have o8 := off 8 (by decide) (by decide)
  have o9 := off 9 (by decide) (by decide)
  have o10 := off 10 (by decide) (by decide)
  have o11 := off 11 (by decide) (by decide)
  have o12 := off 12 (by decide) (by decide)
  have o13 := off 13 (by decide) (by decide)
  have o14 := off 14 (by decide) (by decide)
  have o15 := off 15 (by decide) (by decide)
  have open1 := match_tor a w b e t lt hw apart
  sail_eval [*, get_int, match_off]
  all_goals rfl

end Restricted
