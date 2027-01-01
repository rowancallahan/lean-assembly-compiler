/- A program that runs one instruction, `ecall`: the second concrete way to leave User mode. -/
import Restricted.WayTimer
import Restricted.WayPmp
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted
open Proven (xval)

theorem cause8 (mc : BitVec 64) :
    Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange mc 63 63 0#1) 62 0 8#63 = 8#64 := by
  unfold Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : ∀ j < 63, (8#63 : BitVec 63).getLsbD j = (8#64 : BitVec 64).getLsbD j := by decide
  have h63 : (8#64 : BitVec 64).getLsbD 63 = false := by decide
  by_cases h : i = 63
  · subst h
    simp [BitVec.getLsbD_or, BitVec.getLsbD_and, h63]
  · have lt : i < 63 := by omega
    simp [BitVec.getLsbD_or, BitVec.getLsbD_and, lt, hi, ← this i lt]
    intro p
    rw [show (9223372036854775808#64 : BitVec 64) = BitVec.twoPow 64 63 from rfl,
      BitVec.getElem_twoPow] at p
    simp at p
    omega

theorem match_inside4 (a b e : BitVec 64) (t : St) (lt : b.toNat < e.toNat)
    (lo : 4 * b.toNat ≤ a.toNat) (hi : a.toNat + 4 ≤ 4 * e.toNat) :
    pmpMatchAddr (.Physaddr a) (to_bits (l := 64) 4) 15#8 e b t = .ok .PMP_Match t := by
  have tor : pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A 15#8) = .TOR := by rfl
  have nat : ∀ v : BitVec 64, BitVec.toNatInt v = (v.toNat : Int) := fun _ => rfl
  have size : BitVec.toNatInt (to_bits (l := 64) 4) = (4 : Int) := by rfl
  have no : zopz0zKzJ_u b e = false := by
    simp [zopz0zKzJ_u, nat]; omega
  have inside : pmpRangeMatch (BitVec.toNatInt b * 4).toNat (BitVec.toNatInt e * 4).toNat
      (BitVec.toNatInt a).toNat (4 : Int).toNat = .PMP_Match := by
    unfold pmpRangeMatch
    rw [if_neg, if_pos]
    · simp [nat]; omega
    · simp [nat]; omega
  unfold pmpMatchAddr
  dsimp only
  rw [tor, size]
  dsimp only
  rw [no]
  exact congrArg (fun z => EStateM.Result.ok z t) inside

/-- The open entry lets User mode fetch a word that lies wholly inside it. -/
theorem user_fetch_free (s : St) (c : Vector (BitVec 8) 64) (pa : Vector (BitVec 64) 64)
    (hc : s.regs.get? .pmpcfg_n = some c) (ha : s.regs.get? .pmpaddr_n = some pa)
    (on : c[1]! = 15#8) (off : ∀ i < 16, i ≠ 1 → c[i]! = 0#8) (b e : BitVec 64)
    (hb : pa[0]! = b) (he : pa[1]! = e) (lt : b.toNat < e.toNat) (a : BitVec 64)
    (inside : 4 * b.toNat ≤ a.toNat ∧ a.toNat + 4 ≤ 4 * e.toNat) :
    pmpCheck (.Physaddr a) 4 (.InstructionFetch ()) .User s = .ok none s := by
  have o0 := off 0 (by decide) (by decide)
  have open1 := match_inside4 a b e s lt inside.1 inside.2
  have off0 : pmpMatchAddr (.Physaddr a) (4#64) 0#8 b 0#64 s = .ok .PMP_NoMatch s :=
    match_off (.Physaddr a) (4#64) 0#64 b 0#64 s 0#8 rfl
  have four : to_bits (l := 64) 4 = 4#64 := by rfl
  rw [four] at open1
  sail_eval frozen[LeanRV64D.Functions.pmpMatchAddr] [*, get_int, off0, open1]
  all_goals rfl

theorem ecall_step (t : St) (ip ms pc vec sv : BitVec 64) (c : Vector (BitVec 8) 64)
    (pa : Vector (BitVec 64) 64)
    (quiet : ip.getLsbD 7 = false)
    (priv : t.regs.get? .cur_privilege = some .User)
    (hart : t.regs.get? .hart_state = some (.HART_ACTIVE ()))
    (misa : HasMisa t)
    (mstatus : t.regs.get? .mstatus = some ms)
    (mprv : _get_Mstatus_MPRV ms = 0#1) (sxl : _get_Mstatus_SXL ms = 2#2)
    (mideleg : t.regs.get? .mideleg = some 0#64) (medeleg : t.regs.get? .medeleg = some 0#64)
    (mip : t.regs.get? .mip = some ip) (mie : t.regs.get? .mie = some 128#64)
    (meip : ∃ b, t.regs.get? .sig_meip = some b) (seip : ∃ b, t.regs.get? .sig_seip = some b)
    (inh : t.regs.get? .mcountinhibit = some 0#32) (icfg : t.regs.get? .minstretcfg = some 0#64)
    (ret : ∃ r, t.regs.get? .minstret = some r) (elp : t.regs.get? .elp = some 0#1)
    (mcause : ∃ c, t.regs.get? .mcause = some c) (mtval : ∃ c, t.regs.get? .mtval = some c)
    (mepc : ∃ c, t.regs.get? .mepc = some c) (next : ∃ c, t.regs.get? .nextPC = some c)
    (hpc : t.regs.get? .PC = some pc) (mtvec : t.regs.get? .mtvec = some vec)
    (direct : ∀ c, tvec_addr vec c = some vec)
    (satp : t.regs.get? .satp = some 0#64) (senv : t.regs.get? .senvcfg = some sv)
    (menv : t.regs.get? .menvcfg = some 0#64) (msec : t.regs.get? .mseccfg = some 0#64)
    (htif : t.regs.get? .htif_tohost_base = some none)
    (pma : t.regs.get? .pma_regions = some [ram])
    (cfg : t.regs.get? .pmpcfg_n = some c) (adr : t.regs.get? .pmpaddr_n = some pa)
    (free : ∀ u : St, u.regs.get? .pmpcfg_n = t.regs.get? .pmpcfg_n →
      u.regs.get? .pmpaddr_n = t.regs.get? .pmpaddr_n →
      pmpCheck (.Physaddr pc) 4 (.InstructionFetch ()) .User u = .ok none u)
    (align : pc.toNat % 4 = 0) (low : 0x80000000 ≤ pc.toNat) (top : pc.toNat + 4 ≤ 0x100000000)
    (c0 : t.mem[pc.toNat]? = some 0x73#8) (c1 : t.mem[pc.toNat + 1]? = some 0#8)
    (c2 : t.mem[pc.toNat + 2]? = some 0#8) (c3 : t.mem[pc.toNat + 3]? = some 0#8) :
    ∃ w, try_step 0 false t = .ok false w ∧ w.regs.get? .cur_privilege = some .Machine ∧
      w.regs.get? .mcause = some 8#64 ∧ w.regs.get? .mepc = some pc ∧
      w.regs.get? .mtval = some 0#64 ∧ (∀ j, xval w.regs j = xval t.regs j) := by
  obtain ⟨b1, h1⟩ := meip; obtain ⟨b2, h2⟩ := seip; obtain ⟨r, hr⟩ := ret
  obtain ⟨mc, hmc⟩ := mcause; obtain ⟨tv, htv⟩ := mtval; obtain ⟨ep, hep⟩ := mepc
  obtain ⟨np, hnp⟩ := next
  obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := misa
  have still : Mk_Minterrupts (ip ||| _update_Minterrupts_SEI (_update_Minterrupts_MEI (0#64) b1) b2)
      &&& 128#64 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h : i = 7
    · subst h
      simp [Mk_Minterrupts, _update_Minterrupts_SEI, _update_Minterrupts_MEI,
        Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', quiet, BitVec.getLsbD_or,
        BitVec.getLsbD_and]
      simpa using quiet
    · have : (128#64 : BitVec 64).getLsbD i = false := by
        rw [show (128#64 : BitVec 64) = BitVec.twoPow 64 7 from rfl, BitVec.getLsbD_twoPow]
        simp; omega
      rw [this, Bool.and_false]
  have := Proven.access0 align; have := Proven.access1 align
  have := Proven.aligned_v align; have := Proven.aligned_p align
  have := in_low (n := 4) (by decide) top
  have long : isRVC ((0x00000073#32 : BitVec 32).setWidth 16) = false := by rfl
  have addr : BitVec.addInt (bits_of_physaddr (.Physaddr (zero_extend
      (bits_of_virtaddr (.Virtaddr pc))))) 0 = pc := by
    simp [Proven.bits_of_physaddr_mk, Proven.bits_of_virtaddr_mk]
  have := word_bytes 0x00000073#32
  have s34 : BitVec.extractLsb' 34 2 ms = 2#2 := sxl
  have free1 := free { t with regs := t.regs.insert .minstret_increment true }
    (by simp [Std.ExtDHashMap.get?_insert]) (by simp [Std.ExtDHashMap.get?_insert])
  apply Exists.intro
  refine And.intro ?run ?facts
  case run =>
    sail_eval frozen[LeanRV64D.Functions.pmpCheck, LeanRV64D.Functions.range_subset]
      [*, free1, addr, ram, direct, hartSupports, matching_pma_region, matching_pma_region_bits_range,
        override_PMA, Functions.not]
    all_goals rfl
  case facts =>
    simp [Std.ExtDHashMap.get?_insert, priv]
    refine ⟨cause8 mc, fun j => ?_⟩
    simp (discharger := decide) only [Proven.xval_insert_other]

end Restricted
