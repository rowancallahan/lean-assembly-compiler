/- The way down as a whole: from Machine mode to a state that satisfies `BoxStart`. -/
import Restricted.WayDown
import Restricted.Box
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted
open Proven (xval xset storeBytes le8)

theorem Steps.append {n m : Nat} {s t u : St} (h : Steps n s t) (g : Steps m t u) :
    Steps (n + m) s u := by
  induction h with
  | nil _ => rw [Nat.zero_add]; exact g
  | cons one _ ih => rw [Nat.add_right_comm]; exact .cons one (ih g)

/-- The last instruction of the way down, `mret`. -/
theorem run_mret_user [SilentCancel] {s : St} {a : A} (r : Rep s a) {w : BitVec 32} (c : Fetch a w)
    (dec : ∀ u : St, Mach u a.m → ext_decode w u = .ok (.Make_instruction_M (.MRET ())) u)
    (mpp : _get_Mstatus_MPP a.m = 0#2) (al : a.mepc.toNat % 4 = 0)
    (lpe : _get_SEnvcfg_LPE a.senvcfg = 0#1) :
    ∃ t, StepTo s t ∧ t.mem = a.mem ∧ t.regs.get? .cur_privilege = some .User ∧
      t.regs.get? .PC = some a.mepc ∧
      (∃ m', t.regs.get? .mstatus = some m' ∧ _get_Mstatus_MPRV m' = 0#1) ∧
      ∀ q, q ≠ .mstatus → q ≠ .cur_privilege → q ≠ .elp → q ≠ .nextPC → q ≠ .PC →
        q ≠ .minstret → q ≠ .minstret_increment → t.regs.get? q = s.regs.get? q := by
  have p := (r.1.put .minstret_increment true (by simp)).put .nextPC (BitVec.addInt a.pc 4)
    (by simp)
  obtain ⟨t, ex, mem, user, npc, ms, keep⟩ := exec_mret p.mach a.mepc mpp p.mepc al p.menvcfg
    a.senvcfg p.senvcfg lpe
  have other : ∀ q, q ≠ Register.mstatus → q ≠ .cur_privilege → q ≠ .elp → q ≠ .nextPC →
      q ≠ .minstret_increment → t.regs.get? q = s.regs.get? q := fun q a1 a2 a3 a4 a5 => by
    rw [keep q a1 a2 a3 a4]
    change ((s.regs.insert .minstret_increment true).insert .nextPC (BitVec.addInt a.pc 4)).get? q = _
    rw [get_put _ _ _ _ (Ne.symm a4), get_put _ _ _ _ (Ne.symm a5)]
  have hh : t.regs.get? .hart_state = some (.HART_ACTIVE ()) := by
    rw [other _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r.1.mach.hart
  obtain ⟨rv, hrv⟩ := r.1.mach.minstret
  have mi : t.regs.get? .minstret = some rv := by
    rw [other _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hrv
  have inc : t.regs.get? .minstret_increment = some true := by
    rw [keep _ (by decide) (by decide) (by decide) (by decide)]
    change ((s.regs.insert .minstret_increment true).insert .nextPC (BitVec.addInt a.pc 4)).get?
      .minstret_increment = _
    rw [get_put _ _ _ _ (by decide)]
    simp [Std.ExtDHashMap.get?_insert]
  have code : Code s a.pc w := ⟨c.align, c.low, c.top, r.1.mem ▸ c.b0, r.1.mem ▸ c.b1,
    r.1.mem ▸ c.b2, r.1.mem ▸ c.b3, c.pmp s r.1.cfg r.1.pa, c.long⟩
  have step := step_way r.1.mach code r.2 dec (by rfl) ex hh npc mi inc
  refine ⟨_, ⟨0, false, false, step⟩, mem.trans r.1.mem, ?_, ?_, ?_, ?_⟩
  · simp [Std.ExtDHashMap.get?_insert, user]
  · simp [Std.ExtDHashMap.get?_insert]
  · obtain ⟨m', h1, h2⟩ := ms
    exact ⟨m', by simp [Std.ExtDHashMap.get?_insert, h1], h2⟩
  · intro q a1 a2 a3 a4 a5 a6 a7
    change ((t.regs.insert .PC a.mepc).insert .minstret (rv + 1)).get? q = _
    rw [get_put _ _ _ _ (Ne.symm a6), get_put _ _ _ _ (Ne.symm a5)]
    exact other q a1 a2 a3 a4 a7

/-- Where the trip starts: Machine mode at the first word of box.S, `a0 = P`, `a1 = lo`,
`a2 = hi`, `a3 = slice`. `v` is the program: its registers, and `pc0` where it goes on. -/
structure MStart (s : St) (a : A) (B : Nat) (P lo hi pc0 : BitVec 64)
    (v : Fin 32 → BitVec 64) : Prop where
  rep : Rep s a
  base : Base B
  code : CodeAt a.mem B
  pc : a.pc = BitVec.ofNat 64 B
  area : Area (lo >>> 2) (hi >>> 2) B P
  a0 : a.x 10 = P
  a1 : a.x 11 = lo
  a2 : a.x 12 = hi
  lo4 : lo.toNat % 4 = 0
  hi4 : hi.toNat % 4 = 0
  lt : lo.toNat < hi.toNat
  hi32 : hi.toNat < 0x100000000
  /-- our code is outside the open region -/
  codeOut : B + 4 * boxCode.length ≤ lo.toNat ∨ hi.toNat ≤ B
  /-- the PMP is as after a reset -/
  off : ∀ i < 64, a.cfg[i]! = 0#8
  mpp : _get_Mstatus_MPP (a.m &&& 18446744073709551607#64) ≠ 2#2
  tlb : s.regs.get? .tlb = some (Vector.replicate _ none)
  word : Word a.mem P.toNat pc0
  pc04 : pc0.toNat % 4 = 0
  words : ∀ i : Fin 32, 1 ≤ i.val → i.val < 32 →
    Word a.mem (P + BitVec.ofNat 64 (8 * i.val)).toNat (v i)
  v0 : v 0 = 0#64
  /-- the open region holds no device -/
  away : DevicesOutside lo.toNat hi.toNat s

attribute [local irreducible] set8 vectorUpdate pmpKeep openCfg8 openPa

/-- An access that the open entry matches lies inside the window. -/
theorem match_inside (x w b e : BitVec 64) (t u : St) (lt : b.toNat < e.toNat)
    (h : pmpMatchAddr (.Physaddr x) w 15#8 e b t = .ok .PMP_Match u) :
    4 * b.toNat ≤ x.toNat ∧ x.toNat + w.toNat ≤ 4 * e.toNat := by
  have tor : pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A 15#8) = .TOR := by rfl
  have nat : ∀ v : BitVec 64, BitVec.toNatInt v = (v.toNat : Int) := fun _ => rfl
  have no : zopz0zKzJ_u b e = false := by simp [zopz0zKzJ_u, nat]; omega
  unfold pmpMatchAddr at h
  dsimp only at h
  rw [tor] at h
  dsimp only at h
  rw [no] at h
  change EStateM.Result.ok (pmpRangeMatch (BitVec.toNatInt b * 4).toNat
    (BitVec.toNatInt e * 4).toNat (BitVec.toNatInt x).toNat (BitVec.toNatInt w).toNat) t = _ at h
  unfold pmpRangeMatch at h
  split at h
  · cases h
  split at h
  · rename_i inside
    simp [nat] at inside
    omega
  · cases h

theorem four {x : BitVec 64} (h : x.toNat % 4 = 0) : 4 * (x >>> 2).toNat = x.toNat := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

/-- The PMP registers the way down leaves are confined to the window. -/
theorem confined_open {t : St} {c : Vector (BitVec 8) 64} {pa : Vector (BitVec 64) 64}
    (lo hi : BitVec 64) (hc : t.regs.get? .pmpcfg_n = some (openCfg8 c))
    (ha : t.regs.get? .pmpaddr_n = some (openPa pa lo hi)) (off : ∀ i < 64, c[i]! = 0#8)
    (lo4 : lo.toNat % 4 = 0) (hi4 : hi.toNat % 4 = 0) (lt : lo.toNat < hi.toNat) :
    Confined lo.toNat hi.toNat t := by
  intro i x w prev q cfg hi64 hcfg hpa hprev hm g
  rw [hc] at hcfg
  cases hcfg
  have off16 : ∀ i < 16, c[i]! = 0#8 := fun i h => off i (by omega)
  have on := set8_on _ (set8_zero c)
  have rest : ∀ i < 64, i ≠ 1 → (openCfg8 c)[i]! = 0#8 := by
    intro i h64 ne
    by_cases h : i < 16
    · unfold openCfg8; exact on.2 i h ne
    · have h16 : 16 ≤ i := by omega
      unfold openCfg8 set8
      simp (discharger := omega) only [get_upd]
      exact off i h64
  by_cases one : i = 1
  case neg =>
    have z := rest i hi64 one
    rw [z] at g
    exact absurd g (by unfold grants; decide)
  subst one
  have cfg1 : (openCfg8 c)[1]! = 15#8 := by unfold openCfg8; exact on.1
  have two : (openPa pa lo hi)[0]! = lo >>> 2 ∧ (openPa pa lo hi)[1]! = hi >>> 2 := by
    unfold openPa; exact pa_two pa (lo >>> 2) (hi >>> 2)
  rw [read_addr 1 t _ _ hc ha] at hpa
  rw [if_neg (by decide), read_addr (1 - 1) t _ _ hc ha] at hprev
  injection hpa with hpa
  injection hprev with hprev
  have e1 : q = hi >>> 2 := hpa.symm.trans two.2
  have e0 : prev = lo >>> 2 := hprev.symm.trans two.1
  rw [cfg1, e1, e0] at hm
  have l := four lo4
  have h := four hi4
  have m := match_inside x w _ _ t t (by omega) hm
  omega

end Restricted
