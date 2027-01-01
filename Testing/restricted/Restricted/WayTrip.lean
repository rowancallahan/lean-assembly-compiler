/- The way down as a whole: from Machine mode to a state that satisfies `BoxStart`. -/
import Restricted.WayDown
import Restricted.Box
import Nano.Base.Enum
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
theorem run_mret_user [SilentCancel] {s : St} {a : A} (r : Rep s a) {w : BitVec 32} {B : Nat} (c : Fetch B a w)
    (dec : ∀ u : St, Mach u a.m → ext_decode w u = .ok (.Make_instruction_M (.MRET ())) u)
    (mpp : _get_Mstatus_MPP a.m = 0#2) (al : a.mepc.toNat % 2 = 0)
    (lpe : _get_SEnvcfg_LPE a.senvcfg = 0#1) :
    ∃ t, Did B s t ∧ t.mem = a.mem ∧ t.regs.get? .cur_privilege = some .User ∧
      t.regs.get? .PC = some a.mepc ∧
      (∃ m', t.regs.get? .mstatus = some m' ∧ _get_Mstatus_MPRV m' = 0#1 ∧
        m' &&& 0x0000000C00006600#64 = a.m &&& 0x0000000C00006600#64 ∧
        m' &&& keptMask = a.m &&& keptMask ∧
        ∀ m0 : BitVec 64, a.m = m0 &&& keptMask → m' = a.m ||| 0x80#64) ∧
      (t.regs.get? .nextPC = some a.mepc ∧ t.regs.get? .minstret_increment = some true) ∧ t.regs.get? .minstret = some (a.minstret + 1) ∧
      t.regs.get? .elp = some 0#1 ∧
      ∀ q, q ≠ .mstatus → q ≠ .cur_privilege → q ≠ .elp → q ≠ .nextPC → q ≠ .PC →
        q ≠ .minstret → q ≠ .minstret_increment → t.regs.get? q = s.regs.get? q := by
  have p := (r.1.put .minstret_increment true (by simp)).put .nextPC (BitVec.addInt a.pc 4)
    (by simp)
  obtain ⟨t, ex, mem, user, npc, ms, elp, keep⟩ := exec_mret p.mach a.mepc mpp p.mepc al p.menvcfg
    a.senvcfg p.senvcfg lpe
  have other : ∀ q, q ≠ Register.mstatus → q ≠ .cur_privilege → q ≠ .elp → q ≠ .nextPC →
      q ≠ .minstret_increment → t.regs.get? q = s.regs.get? q := fun q a1 a2 a3 a4 a5 => by
    rw [keep q a1 a2 a3 a4]
    change ((s.regs.insert .minstret_increment true).insert .nextPC (BitVec.addInt a.pc 4)).get? q = _
    rw [get_put _ _ _ _ (Ne.symm a4), get_put _ _ _ _ (Ne.symm a5)]
  have hh : t.regs.get? .hart_state = some (.HART_ACTIVE ()) := by
    rw [other _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r.1.mach.hart
  have hrv := r.1.minstret
  have mi : t.regs.get? .minstret = some a.minstret := by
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
  obtain ⟨k, hk, codeAt, hp, hw⟩ := c.box
  have fine : ClockSteps.Fine (.Make_instruction_M (.MRET ())) (next s a.pc) a.m :=
    fun E _ _ => ⟨E, .mret inferInstance a.mepc a.senvcfg mpp p.mepc al p.menvcfg p.senvcfg lpe⟩
  refine ⟨_, ⟨⟨0, false, false, step⟩, k, hk, _, a.m, r.1.mem ▸ codeAt, hp ▸ r.2, r.1.mach,
    hp ▸ hw ▸ code, hw ▸ dec, by rfl, hp ▸ fine, (fun h => by cases h),
    fun e => (r.1.x 5).trans (c.timer (hw.trans e))⟩,
    mem.trans r.1.mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Std.ExtDHashMap.get?_insert, user]
  · simp [Std.ExtDHashMap.get?_insert]
  · obtain ⟨m', h1, h2⟩ := ms
    exact ⟨m', by simp [Std.ExtDHashMap.get?_insert, h1], h2⟩
  · refine ⟨by simp [Std.ExtDHashMap.get?_insert, npc], ?_⟩
    rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]
    exact inc
  · simp [Std.ExtDHashMap.get?_insert]
  · simp [Std.ExtDHashMap.get?_insert, elp]
  · intro q a1 a2 a3 a4 a5 a6 a7
    change ((t.regs.insert .PC a.mepc).insert .minstret (a.minstret + 1)).get? q = _
    rw [get_put _ _ _ _ (Ne.symm a6), get_put _ _ _ _ (Ne.symm a5)]
    exact other q a1 a2 a3 a4 a7

/-- Where the trip starts: Machine mode at the first word of box.S, `a0 = P`, `a1 = lo`,
`a2 = hi`, `a3 = slice`. `v` is the program: its registers, and `pc0` where it goes on.

Two kinds of condition. ONCE AT POWER-UP, owed by start code, and kept by a trip (`next_trip`):
all 64 PMP entries zero (`off`); in `rep`: `misa`, `menvcfg = 0`, `mseccfg = 0`, `SXL = 2`, no
`tohost`, `mcountinhibit = 0`, `minstretcfg = 0`, one memory region. EACH TIME, owed by the
caller: Machine mode with `MIE = 0`, `MPRV = 0` (in `rep`), `mpp`, and everything about `P`, the
code, the window, the alignment and the program. -/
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
  word : Word a.mem P.toNat pc0
  pc02 : pc0.toNat % 2 = 0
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

/-- Saving our registers leaves our code alone. -/
theorem saveOurs_code {b e B P} (area : Area b e B P) {m : Bytes} {x : Fin 32 → BitVec 64}
    (c : CodeAt m B) : CodeAt (saveOurs m P x) B := by
  unfold saveOurs
  exact (area.keeps 47 (by decide) (v := x 27) (area.keeps 46 (by decide) (v := x 26) (area.keeps 45 (by decide) (v := x 25) (area.keeps 44 (by decide) (v := x 24) (area.keeps 43 (by decide) (v := x 23) (area.keeps 42 (by decide) (v := x 22) (area.keeps 41 (by decide) (v := x 21) (area.keeps 40 (by decide) (v := x 20) (area.keeps 39 (by decide) (v := x 19) (area.keeps 38 (by decide) (v := x 18) (area.keeps 37 (by decide) (v := x 9) (area.keeps 36 (by decide) (v := x 8) (area.keeps 35 (by decide) (v := x 4) (area.keeps 34 (by decide) (v := x 3) (area.keeps 33 (by decide) (v := x 2) (area.keeps 32 (by decide) (v := x 1) c))))))))))))))))

/-- Saving our registers leaves the words below offset 256 of `P` alone. -/
theorem saveOurs_word {b e B P} (area : Area b e B P) {m : Bytes} {x : Fin 32 → BitVec 64}
    (j : Nat) (hj : j < 32) {v : BitVec 64} (w : Word m (P + BitVec.ofNat 64 (8 * j)).toNat v) :
    Word (saveOurs m P x) (P + BitVec.ofNat 64 (8 * j)).toNat v := by
  have n := off_toNat area.top (8 * j) (by omega)
  have other : ∀ k < 400, 256 ≤ k → (P + BitVec.ofNat 64 k).toNat + 8
      ≤ (P + BitVec.ofNat 64 (8 * j)).toNat ∨
      (P + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (P + BitVec.ofNat 64 k).toNat := by
    intro k hk low
    have := off_toNat area.top k hk
    omega
  unfold saveOurs
  exact ((((((((((((((((w.other (other 256 (by decide) (by decide))).other (other 264 (by decide) (by decide))).other (other 272 (by decide) (by decide))).other (other 280 (by decide) (by decide))).other (other 288 (by decide) (by decide))).other (other 296 (by decide) (by decide))).other (other 304 (by decide) (by decide))).other (other 312 (by decide) (by decide))).other (other 320 (by decide) (by decide))).other (other 328 (by decide) (by decide))).other (other 336 (by decide) (by decide))).other (other 344 (by decide) (by decide))).other (other 352 (by decide) (by decide))).other (other 360 (by decide) (by decide))).other (other 368 (by decide) (by decide))).other (other 376 (by decide) (by decide)))

/-- The same x registers, the same `xval`. -/
theorem xval_same {m m' : Proven.Regs} (h : ∀ q ∈ Proven.xregs, m'.get? q = m.get? q)
    (j : Fin 32) : xval m' j = xval m j := by
  enum_cases j <;> simp only [xval]
  all_goals rw [h _ (by decide)]

/-- what the way down leaves in the registers that it writes: each a formula of what was there -/
structure Written (t : St) (a : A) (pc0 : BitVec 64) : Prop where
  mstatus : t.regs.get? .mstatus = some ((a.m &&& keptMask) ||| 0x80#64)
  senvcfg : t.regs.get? .senvcfg = some (a.senvcfg &&& senvKeep)
  mie : t.regs.get? .mie = some ((a.mie &&& mieKeep) ||| 128#64)
  mip : t.regs.get? .mip = some (Sail.BitVec.updateSubrange a.mip 7 7
    (bool_to_bit (zopz0zIzJ_u (a.mtime + a.x 13) a.mtime)))
  mtime : t.regs.get? .mtime = some a.mtime
  mcause : t.regs.get? .mcause = some a.mcause
  mtval : t.regs.get? .mtval = some a.mtval
  tlb : t.regs.get? .tlb = some (Vector.replicate _ none)
  mepc : t.regs.get? .mepc = some pc0
  nextPC : t.regs.get? .nextPC = some pc0
  counting : t.regs.get? .minstret_increment = some true
  minstret : t.regs.get? .minstret = some (ticks 78 a.minstret)
  mcounteren : t.regs.get? .mcounteren = some 0#32

/-- The way down, from `MStart`: 78 instructions, and the program is in its box. -/
theorem down_via [SilentCancel] {s : St} {a : A} {B : Nat} {P lo hi pc0 : BitVec 64}
    {v : Fin 32 → BitVec 64} (m : MStart s a B P lo hi pc0 v) :
    ∃ t sv, Via B 78 s t ∧ BoxStart lo.toNat hi.toNat t ∧
      t.regs.get? .PC = some pc0 ∧
      (∀ j, xval t.regs j = v j) ∧
      t.regs.get? .mtvec = some (BitVec.ofNat 64 (B + 4 * 78)) ∧
      t.regs.get? .medeleg = some 0#64 ∧ t.regs.get? .mideleg = some 0#64 ∧
      t.regs.get? .mscratch = some P ∧ t.regs.get? .satp = some 0#64 ∧
      t.regs.get? .senvcfg = some sv ∧
      t.regs.get? .mtimecmp = some (a.mtime + a.x 13) ∧
      t.mem = saveOurs a.mem P a.x ∧
      (∃ m', t.regs.get? .mstatus = some m' ∧ _get_Mstatus_SXL m' = 2#2 ∧
        _get_Mstatus_FS m' = 0#2 ∧ _get_Mstatus_VS m' = 0#2 ∧
        m' &&& keptMask = a.m &&& keptMask) ∧
      (∀ r ∈ [Register.minstret, .mip, .mie, .sig_meip, .sig_seip, .mcounteren, .nextPC, .mepc,
        .mtval, .mtime, .tlb] ++ Proven.xregs, t.regs.get? r ≠ none) ∧
      (t.regs.get? .mcountinhibit = some 0#32 ∧ t.regs.get? .minstretcfg = some 0#64 ∧
        t.regs.get? .pma_regions = some [ram]) ∧
      (t.regs.get? .pmpcfg_n = some (openCfg8 a.cfg) ∧
        t.regs.get? .pmpaddr_n = some (openPa a.pa lo hi) ∧
        t.regs.get? .menvcfg = some 0#64 ∧ t.regs.get? .mseccfg = some 0#64 ∧
        t.regs.get? .misa = some 0x800000000014112F#64 ∧
        t.regs.get? .htif_tohost_base = some none ∧
        (∃ ip, t.regs.get? .mip = some ip ∧ _get_Minterrupts_MTI ip
          = bool_to_bit (zopz0zIzJ_u (a.mtime + a.x 13) a.mtime)) ∧
        (∃ mi, t.regs.get? .mie = some mi ∧ _get_Minterrupts_MTI mi = 1#1 ∧
          (a.mie = 0#64 → mi = 128#64)) ∧
        t.regs.get? .hart_state = some (.HART_ACTIVE ()) ∧
        t.regs.get? .elp = some 0#1 ∧ t.regs.get? .mcause ≠ none ∧
        (∀ r, Kept r → t.regs.get? r = a.rest r) ∧ Written t a pc0) := by
  have off16 : ∀ i < 16, a.cfg[i]! = 0#8 := fun i h => m.off i (by omega)
  have len := length_box
  have lo4 := four m.lo4
  have hi4 := four m.hi4
  have lt4 : (lo >>> 2).toNat < (hi >>> 2).toNat := by have := m.lt; omega
  have out : B + 4 * boxCode.length ≤ 4 * (lo >>> 2).toNat ∨ 4 * (hi >>> 2).toNat ≤ B := by
    rw [lo4, hi4]; exact m.codeOut
  have zero : B + 4 * boxCode.length ≤ 4 * (0#64).toNat ∨ 4 * (0#64).toNat ≤ B :=
    Or.inr (by simp)
  have area0 : Area 0#64 0#64 B P :=
    ⟨m.area.align, m.area.low, m.area.top, Or.inr (by simp), m.area.code⟩
  have pc : a.pc = BitVec.ofNat 64 (B + 4 * 0) := m.pc
  have at_ : ∀ k, (BitVec.ofNat 64 (B + 4 * k) : BitVec 64) = BitVec.ofNat 64 (B + 4 * k) :=
    fun _ => rfl
  obtain ⟨s1, m1, k1, run1', r1⟩ := down_cli m.rep m.base m.code pc (gate_off off16) zero m.mpp
  obtain ⟨b1, e1, r1⟩ := name r1
  have n1 : b1 = { a with pc := BitVec.ofNat 64 (B + 4 * 1), minstret := ticks 1 a.minstret, m := m1 } := e1
  obtain ⟨s2, run2, r2⟩ := down_save r1 m.base (by rw [n1]; exact m.code) (by rw [n1])
    (by rw [n1]; exact gate_off off16) zero P area0 (by rw [n1]; exact m.a0)
  obtain ⟨b2, e2, r2⟩ := name r2
  have n2 : b2 = { a with pc := BitVec.ofNat 64 (B + 4 * 17), minstret := ticks 17 a.minstret, m := m1, mem := saveOurs a.mem P a.x } := by rw [e2, n1] <;> rfl
  have code2 : CodeAt (saveOurs a.mem P a.x) B := saveOurs_code m.area m.code
  obtain ⟨s3, run3, r3⟩ := down_vec r2 m.base (by rw [n2]; exact code2) (by rw [n2])
    (by rw [n2]; exact gate_off off16) zero
  obtain ⟨b3, e3, r3⟩ := name r3
  obtain ⟨x3, hx3⟩ : ∃ x : Fin 32 → BitVec 64, x = upd (upd a.x (5#5).toFin
      (BitVec.ofNat 64 (B + 4 * 18))) (5#5).toFin (BitVec.ofNat 64 (B + 4 * 78)) := ⟨_, rfl⟩
  have n3 : b3 = { a with pc := BitVec.ofNat 64 (B + 4 * 23), minstret := ticks 23 a.minstret, m := m1, mem := saveOurs a.mem P a.x, x := x3, mscratch := a.x 10, mtvec := BitVec.ofNat 64 (B + 4 * 78), medeleg := 0#64, mideleg := 0#64 } := by
    rw [e3, n2, hx3] <;> rfl
  have x3_10 : x3 10 = P := by rw [hx3]; simp [upd, m.a0]
  have x3_11 : x3 11 = lo := by rw [hx3]; simp [upd, m.a1]
  have x3_12 : x3 12 = hi := by rw [hx3]; simp [upd, m.a2]
  have x3_13 : x3 13 = a.x 13 := by rw [hx3]; simp [upd]
  obtain ⟨s4, run4, r4⟩ := down_pmp r3 m.base (by rw [n3]; exact code2) (by rw [n3]) lo hi
    (by rw [n3]; exact off16) (by rw [n3]; exact x3_11) (by rw [n3]; exact x3_12)
    (by have := m.lt; have := m.hi32; omega) m.hi32 lt4 out
  obtain ⟨b4, e4, r4⟩ := name r4
  obtain ⟨x4, hx4⟩ : ∃ x : Fin 32 → BitVec 64, x = upd (upd (upd (upd x3 (11#5).toFin (lo >>> 2))
      (12#5).toFin (hi >>> 2)) (5#5).toFin (4096#64)) (5#5).toFin (0x0F00#64) := ⟨_, rfl⟩
  have n4 : b4 = { a with pc := BitVec.ofNat 64 (B + 4 * 33), minstret := ticks 33 a.minstret, m := m1, mem := saveOurs a.mem P a.x, x := x4, mscratch := a.x 10, mtvec := BitVec.ofNat 64 (B + 4 * 78), medeleg := 0#64, mideleg := 0#64, cfg := openCfg8 a.cfg, pa := openPa a.pa lo hi, tlb := Vector.replicate _ none } := by
    rw [e4, n3, hx4]; unfold openCfg8 openPa; rfl <;> rfl
  have gate : Gate (lo >>> 2) (hi >>> 2) (openCfg8 a.cfg) (openPa a.pa lo hi) := by
    unfold openCfg8 openPa; exact open_gate a lo hi off16 lt4
  have x4_10 : x4 10 = P := by rw [hx4]; simp [upd, x3_10]
  have x4_13 : x4 13 = a.x 13 := by rw [hx4]; simp [upd, x3_13]
  obtain ⟨s5, sv, ms, mi, sse, zeroed, qi, run5, r5⟩ := down_switch r4 m.base (by rw [n4]; exact code2)
    (by rw [n4]) (by rw [n4]; exact gate) out
  have zeroed : Zeroed m1 ms := by rw [n4] at zeroed; exact zeroed
  obtain ⟨b5, e5, r5⟩ := name r5
  obtain ⟨x5, hx5⟩ : ∃ x : Fin 32 → BitVec 64, x = upd x4 (5#5).toFin (128#64) := ⟨_, rfl⟩
  have n5 : b5 = { a with pc := BitVec.ofNat 64 (B + 4 * 39), minstret := ticks 39 a.minstret, mcounteren := 0#32, m := ms, mem := saveOurs a.mem P a.x, x := x5, mscratch := a.x 10, mtvec := BitVec.ofNat 64 (B + 4 * 78), medeleg := 0#64, mideleg := 0#64, cfg := openCfg8 a.cfg, pa := openPa a.pa lo hi, tlb := Vector.replicate _ none, satp := 0#64, senvcfg := sv, mie := mi } := by
    rw [e5, n4, hx5] <;> rfl
  have x5_10 : x5 10 = P := by rw [hx5]; simp [upd, x4_10]
  have x5_13 : x5 13 = a.x 13 := by rw [hx5]; simp [upd, x4_13]
  have away : 4 * (hi >>> 2).toNat ≤ 0x2000000 ∨ 0x200C000 ≤ 4 * (lo >>> 2).toNat := by
    have := m.away.1; unfold Clear at this; have := m.lt; omega
  obtain ⟨s6, ip, qp, run6, r6⟩ := down_timer r5 m.base (by rw [n5]; exact code2) (by rw [n5])
    (by rw [n5]; exact gate) out away
  obtain ⟨b6, e6, r6⟩ := name r6
  obtain ⟨x6, hx6⟩ : ∃ x : Fin 32 → BitVec 64, x = upd (upd (upd (upd x5 (5#5).toFin
      (0x200C000#64)) (6#5).toFin (a.mtime)) (6#5).toFin (a.mtime + x5 13)) (5#5).toFin
      (0x2004000#64) := ⟨_, rfl⟩
  have n6 : b6 = { a with pc := BitVec.ofNat 64 (B + 4 * 44), minstret := ticks 44 a.minstret, mcounteren := 0#32, m := ms, mem := saveOurs a.mem P a.x, x := x6, mscratch := a.x 10, mtvec := BitVec.ofNat 64 (B + 4 * 78), medeleg := 0#64, mideleg := 0#64, cfg := openCfg8 a.cfg, pa := openPa a.pa lo hi, tlb := Vector.replicate _ none, satp := 0#64, senvcfg := sv, mtimecmp := a.mtime + a.x 13, mie := mi, mip := ip } := by
    rw [e6, n5, hx6]; simp only [x5_13] <;> rfl
  have x6_10 : x6 10 = P := by rw [hx6]; simp [upd, x5_10]
  have area := m.area
  have word2 : Word (saveOurs a.mem P a.x) P.toNat pc0 := by
    have z : P + BitVec.ofNat 64 (8 * 0) = P := BitVec.add_zero P
    have q := saveOurs_word (x := a.x) area 0 (by decide) (v := pc0) (by rw [z]; exact m.word)
    rwa [z] at q
  have words2 : ∀ i : Fin 32, 1 ≤ i.val → i.val < 32 →
      Word (saveOurs a.mem P a.x) (P + BitVec.ofNat 64 (8 * i.val)).toNat (v i) :=
    fun i h1 h2 => saveOurs_word area i.val h2 (m.words i h1 h2)
  obtain ⟨s7, run7, r7⟩ := down_pc r6 m.base (by rw [n6]; exact code2) (by rw [n6])
    (by rw [n6]; exact gate) out P pc0 area (by rw [n6]; exact x6_10)
    (by rw [n6]; exact word2) m.pc02
  obtain ⟨b7, e7, r7⟩ := name r7
  obtain ⟨x7, hx7⟩ : ∃ x : Fin 32 → BitVec 64, x = upd x6 (5#5).toFin pc0 := ⟨_, rfl⟩
  have n7 : b7 = { a with pc := BitVec.ofNat 64 (B + 4 * 46), minstret := ticks 46 a.minstret, mcounteren := 0#32, m := ms, mem := saveOurs a.mem P a.x, x := x7, mscratch := a.x 10, mtvec := BitVec.ofNat 64 (B + 4 * 78), medeleg := 0#64, mideleg := 0#64, cfg := openCfg8 a.cfg, pa := openPa a.pa lo hi, tlb := Vector.replicate _ none, satp := 0#64, senvcfg := sv, mtimecmp := a.mtime + a.x 13, mepc := pc0, mie := mi, mip := ip } := by rw [e7, n6, hx7] <;> rfl
  have x7_10 : x7 10 = P := by rw [hx7]; simp [upd, x6_10]
  obtain ⟨s8, run8, r8⟩ := down_load r7 m.base (by rw [n7]; exact code2) (by rw [n7])
    (by rw [n7]; exact gate) out P v area (by rw [n7]; exact x7_10)
    (by rw [n7]; exact words2) m.v0
  obtain ⟨b8, e8, r8⟩ := name r8
  have n8 : b8 = { a with pc := BitVec.ofNat 64 (B + 4 * 77), minstret := ticks 77 a.minstret, mcounteren := 0#32, m := ms, mem := saveOurs a.mem P a.x, x := v, mscratch := a.x 10, mtvec := BitVec.ofNat 64 (B + 4 * 78), medeleg := 0#64, mideleg := 0#64, cfg := openCfg8 a.cfg, pa := openPa a.pa lo hi, tlb := Vector.replicate _ none, satp := 0#64, senvcfg := sv, mtimecmp := a.mtime + a.x 13, mepc := pc0, mie := mi, mip := ip } := by rw [e8, n7] <;> rfl
  have f := fetch_at (a := b8) (k := 77) m.base (b := lo >>> 2) (e := hi >>> 2)
    (by rw [n8]; exact code2) (by decide) (by rw [n8]) (by rw [n8]; exact gate) out (by rfl)
  obtain ⟨t, one, mem, user, npc, ⟨m', ms', mprv, same, kept_m⟩, npc4, mi4, elp4, keep⟩ := run_mret_user r8 f
    (fun u h => dec_30200073 u _ h) (by rw [n8]; exact zeroed.mpp) (by rw [n8]; exact m.pc02)
    (by rw [n8]; exact sse.2.1)
  have mem : t.mem = saveOurs a.mem P a.x := by rw [mem, n8]
  have npc : t.regs.get? .PC = some pc0 := by rw [npc, n8]
  have body := r8.1
  have kept : ∀ q, q ≠ Register.mstatus → q ≠ .cur_privilege → q ≠ .elp → q ≠ .nextPC →
      q ≠ .PC → q ≠ .minstret → q ≠ .minstret_increment → ∀ val, s8.regs.get? q = some val →
      t.regs.get? q = some val :=
    fun q a1 a2 a3 a4 a5 a6 a7 val e => (keep q a1 a2 a3 a4 a5 a6 a7).trans e
  have get : ∀ q val, q ∈ [Register.mtvec, .medeleg, .mideleg, .mscratch, .satp, .senvcfg,
      .mtimecmp, .pmpcfg_n, .pmpaddr_n, .htif_tohost_base, .menvcfg, .mseccfg, .misa,
      .mcountinhibit, .minstretcfg, .pma_regions, .mip, .mie, .hart_state] → s8.regs.get? q = some val →
      t.regs.get? q = some val := by
    intro q val h e
    refine kept q ?_ ?_ ?_ ?_ ?_ ?_ ?_ val e <;>
      (rintro rfl; simp at h)
  have had : ∀ q val, s8.regs.get? q = some val → q ≠ Register.mstatus → q ≠ .cur_privilege →
      q ≠ .elp → q ≠ .nextPC → q ≠ .PC → q ≠ .minstret → q ≠ .minstret_increment →
      t.regs.get? q ≠ none := fun q val e a1 a2 a3 a4 a5 a6 a7 => by
    rw [kept q a1 a2 a3 a4 a5 a6 a7 val e]; simp
  have htif := get .htif_tohost_base none (by simp) body.mach.htif
  have cfg := get .pmpcfg_n (openCfg8 a.cfg) (by simp) (by rw [body.cfg, n8])
  have pa := get .pmpaddr_n (openPa a.pa lo hi) (by simp) (by rw [body.pa, n8])
  have senv := get .senvcfg sv (by simp) (by rw [body.senvcfg, n8])
  have region : Confined lo.toNat hi.toNat t :=
    confined_open lo hi cfg pa m.off m.lo4 m.hi4 m.lt
  refine ⟨t, sv, ?_, ⟨user, ?_, region, ?_, ?_⟩, npc, ?_,
    get _ _ (by simp) (by rw [body.mtvec, n8]), get _ _ (by simp) (by rw [body.medeleg, n8]),
    get _ _ (by simp) (by rw [body.mideleg, n8]),
    get _ _ (by simp) (by rw [body.mscratch, n8, m.a0]),
    get _ _ (by simp) (by rw [body.satp, n8]), senv,
    get _ _ (by simp) (by rw [body.mtimecmp, n8]), mem,
    ⟨m', ms', ?_, ?_, ?_, ?_⟩, ?_,
    ⟨get _ _ (by simp) body.mach.mcountinhibit, get _ _ (by simp) body.mach.minstretcfg,
      get _ _ (by simp) body.mach.pma⟩,
    ⟨cfg, pa, get _ _ (by simp) body.menvcfg, get _ _ (by simp) body.mach.mseccfg,
      get _ _ (by simp) body.mach.misa, htif,
      ⟨ip, get _ _ (by simp) (by rw [body.mip, n8]), by rw [n5] at qp; simp only [x5_13] at qp; exact qp.1⟩,
      ⟨mi, get _ _ (by simp) (by rw [body.mie, n8]), qi.1,
        fun z => qi.2.1 (by rw [n4]; exact z)⟩,
      get _ _ (by simp) body.mach.hart, elp4,
      had _ _ body.mcause (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), fun r kr => (keep r (kr.ne .mstatus (by decide))
        (kr.ne .cur_privilege (by decide)) (kr.ne .elp (by decide)) (kr.ne .nextPC (by decide))
        (kr.ne .PC (by decide)) (kr.ne .minstret (by decide))
        (kr.ne .minstret_increment (by decide))).trans ((body.rest r kr).trans (by rw [n8])),
        ?written⟩⟩
  case written =>
    have at_ : ∀ q val, s8.regs.get? q = some val → q ∈ [Register.mtime, .mcause, .mtval, .tlb,
        .mepc] → t.regs.get? q = some val := fun q val e h => by
      refine kept q ?_ ?_ ?_ ?_ ?_ ?_ ?_ val e <;> (rintro rfl; simp at h)
    have msk : ms = a.m &&& keptMask := zeroed.eq.trans k1
    have m8 : b8.m = ms := by rw [n8]
    exact
      { mstatus := by rw [ms', kept_m.2 a.m (m8.trans msk), m8, msk]
        senvcfg := by rw [senv, sse.2.2, n4]
        mie := by rw [get .mie mi (by simp) (by rw [body.mie, n8]), qi.2.2, n4]
        mip := by
          rw [get .mip ip (by simp) (by rw [body.mip, n8])]
          rw [n5] at qp; simp only [x5_13] at qp; rw [qp.2]
        mtime := at_ _ _ (by rw [body.mtime, n8]) (by simp)
        mcause := at_ _ _ (by rw [body.mcause, n8]) (by simp)
        mtval := at_ _ _ (by rw [body.mtval, n8]) (by simp)
        tlb := at_ _ _ (by rw [body.tlb, n8]) (by simp)
        mepc := at_ _ _ (by rw [body.mepc, n8]) (by simp)
        nextPC := by rw [npc4.1, n8]
        counting := npc4.2
        minstret := by rw [mi4, n8]; rfl
        mcounteren := (kept _ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) _ body.mcounteren).trans (by rw [n8]) }
  · exact run1'.append (run2.append (run3.append (run4.append (run5.append (run6.append
      (run7.append (run8.append
        (.cons (inBox_of r8 (by rw [n8]) (k := 77) (by decide)) one (.nil _)))))))))
  · intro x hx
    rw [ms'] at hx; cases hx; exact mprv
  · intro x hx
    rw [senv] at hx; cases hx; exact sse.1
  · refine ⟨m.away.1, m.away.2.1, fun base h => ?_⟩
    rw [htif] at h; cases h
  · intro j
    have same : ∀ q ∈ Proven.xregs, t.regs.get? q = s8.regs.get? q := by
      intro q h
      refine keep q ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (rintro rfl; simp [Proven.xregs] at h)
    rw [xval_same same, body.x j, n8]
  · exact (field same 35 34 (by decide)).trans r8.1.mach.sxl
  · exact (field same 14 13 (by decide)).trans (by rw [n8]; exact zeroed.fs)
  · exact (field same 10 9 (by decide)).trans (by rw [n8]; exact zeroed.vs)
  · rw [kept_m.1, n8]
    show ms &&& keptMask = a.m &&& keptMask
    rw [zeroed.eq, BitVec.and_assoc, BitVec.and_self, k1]
  · intro r hr
    have some' : ∀ {α : Type} {o : Option α}, (∃ x, o = some x) → o ≠ none := fun ⟨_, h⟩ => by
      rw [h]; simp
    rcases List.mem_append.1 hr with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact some' ⟨_, mi4⟩
      · obtain ⟨x, e⟩ := body.mach.mip
        exact had _ x e (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)
      · obtain ⟨x, e⟩ := body.mach.mie
        exact had _ x e (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)
      · obtain ⟨x, e⟩ := body.mach.sig_meip
        exact had _ x e (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)
      · obtain ⟨x, e⟩ := body.mach.sig_seip
        exact had _ x e (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)
      · exact had _ _ body.mcounteren (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)
      · exact some' ⟨_, npc4.1⟩
      · exact had _ _ body.mepc (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
      · exact had _ _ body.mtval (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
      · exact had _ _ body.mtime (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
      · exact had _ _ body.tlb (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
    · have c : s8.regs.contains r = true := body.mach.xs r h
      rw [Std.ExtDHashMap.contains_eq_isSome_get?] at c
      obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 c
      have x8 : ∀ q ∈ Proven.xregs, q ≠ Register.mstatus ∧ q ≠ .cur_privilege ∧ q ≠ .elp ∧
          q ≠ .nextPC ∧ q ≠ .PC ∧ q ≠ .minstret ∧ q ≠ .minstret_increment := by decide
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := x8 r h
      exact had r x e a1 a2 a3 a4 a5 a6 a7

/-- the same, not saying where it was on the way -/
theorem down_ok [SilentCancel] {s : St} {a : A} {B : Nat} {P lo hi pc0 : BitVec 64}
    {v : Fin 32 → BitVec 64} (m : MStart s a B P lo hi pc0 v) :
    ∃ t sv, Steps 78 s t ∧ BoxStart lo.toNat hi.toNat t ∧
      t.regs.get? .PC = some pc0 ∧
      (∀ j, xval t.regs j = v j) ∧
      t.regs.get? .mtvec = some (BitVec.ofNat 64 (B + 4 * 78)) ∧
      t.regs.get? .medeleg = some 0#64 ∧ t.regs.get? .mideleg = some 0#64 ∧
      t.regs.get? .mscratch = some P ∧ t.regs.get? .satp = some 0#64 ∧
      t.regs.get? .senvcfg = some sv ∧
      t.regs.get? .mtimecmp = some (a.mtime + a.x 13) ∧
      t.mem = saveOurs a.mem P a.x ∧
      (∃ m', t.regs.get? .mstatus = some m' ∧ _get_Mstatus_SXL m' = 2#2 ∧
        _get_Mstatus_FS m' = 0#2 ∧ _get_Mstatus_VS m' = 0#2 ∧
        m' &&& keptMask = a.m &&& keptMask) ∧
      (∀ r ∈ [Register.minstret, .mip, .mie, .sig_meip, .sig_seip, .mcounteren, .nextPC, .mepc,
        .mtval, .mtime, .tlb] ++ Proven.xregs, t.regs.get? r ≠ none) ∧
      (t.regs.get? .mcountinhibit = some 0#32 ∧ t.regs.get? .minstretcfg = some 0#64 ∧
        t.regs.get? .pma_regions = some [ram]) ∧
      (t.regs.get? .pmpcfg_n = some (openCfg8 a.cfg) ∧
        t.regs.get? .pmpaddr_n = some (openPa a.pa lo hi) ∧
        t.regs.get? .menvcfg = some 0#64 ∧ t.regs.get? .mseccfg = some 0#64 ∧
        t.regs.get? .misa = some 0x800000000014112F#64 ∧
        t.regs.get? .htif_tohost_base = some none ∧
        (∃ ip, t.regs.get? .mip = some ip ∧ _get_Minterrupts_MTI ip
          = bool_to_bit (zopz0zIzJ_u (a.mtime + a.x 13) a.mtime)) ∧
        (∃ mi, t.regs.get? .mie = some mi ∧ _get_Minterrupts_MTI mi = 1#1 ∧
          (a.mie = 0#64 → mi = 128#64)) ∧
        t.regs.get? .hart_state = some (.HART_ACTIVE ()) ∧
        t.regs.get? .elp = some 0#1 ∧ t.regs.get? .mcause ≠ none ∧
        (∀ r, Kept r → t.regs.get? r = a.rest r) ∧ Written t a pc0) := by
  obtain ⟨t, sv, v, rest⟩ := down_via m
  exact ⟨t, sv, v.steps, rest⟩

end Restricted
