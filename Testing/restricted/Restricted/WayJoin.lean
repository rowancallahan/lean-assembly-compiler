/- One whole trip: down, any number of User steps, the trap, and up to our caller. -/
import Restricted.WayUp
import Restricted.WayLand
import Restricted.WayTimer
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted
open Proven (xval xset storeBytes le8)
attribute [local irreducible] set8 vectorUpdate pmpKeep openCfg8 openPa

/-- Writing eight configuration bytes leaves the ones above them. -/
theorem set8_far (c : Vector (BitVec 8) 64) (b : Nat) (v w : BitVec 8) (i : Nat) (h : b + 8 ≤ i) :
    (set8 c b v w)[i]! = c[i]! := by
  unfold set8
  rw [get_upd _ _ _ _ (by omega), get_upd _ _ _ _ (by omega), get_upd _ _ _ _ (by omega),
    get_upd _ _ _ _ (by omega), get_upd _ _ _ _ (by omega), get_upd _ _ _ _ (by omega),
    get_upd _ _ _ _ (by omega), get_upd _ _ _ _ (by omega)]

/-- A direct trap vector sends every cause to its base. -/
theorem tvec_direct (c : BitVec 64) {n : Nat} (h : n % 4 = 0) (top : n < 2 ^ 64) :
    tvec_addr (BitVec.ofNat 64 n) c = some (BitVec.ofNat 64 n) := by
  have mode : _get_Mtvec_Mode (BitVec.ofNat 64 n) = 0#2 := mode4 h
  have direct : trapVectorMode_forwards 0#2 = .TV_Direct := by rfl
  have base : _get_Mtvec_Base (BitVec.ofNat 64 n) +++ (0b00#2 : BitVec 2) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    have e : (_get_Mtvec_Base (BitVec.ofNat 64 n)).toNat = n / 4 := by
      simp [_get_Mtvec_Base, Sail.BitVec.extractLsb, BitVec.extractLsb'_toNat,
        Nat.shiftRight_eq_div_pow]
      omega
    have z : (0b00#2 : BitVec 2).toNat = 0 := by rfl
    rw [BitVec.toNat_append, e, z, Nat.or_zero, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  unfold tvec_addr
  rw [mode, direct]
  exact congrArg some base

/-- The word `saveOurs` put at offset `256 + 8*k`. -/
theorem saved_word (m : Bytes) (P : BitVec 64) (x : Fin 32 → BitVec 64)
    (top : P.toNat + 400 ≤ 0x100000000) (reg : Fin 32) (off : Nat)
    (h : (reg, off) ∈ [((1 : Fin 32), 256), (2, 264), (3, 272), (4, 280), (8, 288), (9, 296),
      (18, 304), (19, 312), (20, 320), (21, 328), (22, 336), (23, 344), (24, 352), (25, 360),
      (26, 368), (27, 376)]) :
    Word (saveOurs m P x) (P + BitVec.ofNat 64 off).toNat (x reg) := by
  have n : ∀ k < 400, (P + BitVec.ofNat 64 k).toNat = P.toNat + k := fun k hk =>
    off_toNat top k hk
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  unfold saveOurs
  simp only [n 256 (by decide), n 264 (by decide), n 272 (by decide), n 280 (by decide),
    n 288 (by decide), n 296 (by decide), n 304 (by decide), n 312 (by decide),
    n 320 (by decide), n 328 (by decide), n 336 (by decide), n 344 (by decide),
    n 352 (by decide), n 360 (by decide), n 368 (by decide), n 376 (by decide)]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (rw [n _ (by decide)]
     repeat' first
      | exact Word.same _ _ _
      | refine Word.other ?_ (by omega))

/-- What the way up writes into `P`: the offset and the value. -/
def progWords (x : Fin 32 → BitVec 64) (mepc mcause mtval : BitVec 64) : List (Nat × BitVec 64) :=
  [(8, x 1),
    (16, x 2),
    (24, x 3),
    (32, x 4),
    (40, x 5),
    (48, x 6),
    (56, x 7),
    (64, x 8),
    (72, x 9),
    (80, x 10),
    (88, x 11),
    (96, x 12),
    (104, x 13),
    (112, x 14),
    (120, x 15),
    (128, x 16),
    (136, x 17),
    (144, x 18),
    (152, x 19),
    (160, x 20),
    (168, x 21),
    (176, x 22),
    (184, x 23),
    (192, x 24),
    (200, x 25),
    (208, x 26),
    (216, x 27),
    (224, x 28),
    (232, x 29),
    (240, x 30),
    (248, x 31),
    (0, Sail.BitVec.update mepc 0 0#1),
    (384, mcause),
    (392, mtval)]

theorem prog_word (m : Bytes) (P : BitVec 64) (x : Fin 32 → BitVec 64) (mepc mcause mtval : BitVec 64)
    (top : P.toNat + 400 ≤ 0x100000000) (off : Nat) (val : BitVec 64)
    (h : (off, val) ∈ progWords x mepc mcause mtval) :
    Word (saveProg m P x mepc mcause mtval) (P + BitVec.ofNat 64 off).toNat val := by
  have n : ∀ k < 400, (P + BitVec.ofNat 64 k).toNat = P.toNat + k := fun k hk =>
    off_toNat top k hk
  simp only [progWords, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  unfold saveProg
  simp only [n 8 (by decide), n 16 (by decide), n 24 (by decide), n 32 (by decide), n 40 (by decide), n 48 (by decide), n 56 (by decide), n 64 (by decide), n 72 (by decide), n 80 (by decide), n 88 (by decide), n 96 (by decide), n 104 (by decide), n 112 (by decide), n 120 (by decide), n 128 (by decide), n 136 (by decide), n 144 (by decide), n 152 (by decide), n 160 (by decide), n 168 (by decide), n 176 (by decide), n 184 (by decide), n 192 (by decide), n 200 (by decide), n 208 (by decide), n 216 (by decide), n 224 (by decide), n 232 (by decide), n 240 (by decide), n 248 (by decide), n 0 (by decide), n 384 (by decide), n 392 (by decide)]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (rw [n _ (by decide)]
     repeat' first
      | exact Word.same _ _ _
      | refine Word.other ?_ (by omega))

/-- What the state holds that `down` leaves, for whoever wants to run the program from it. -/
structure Entered (t : St) (a : A) (B : Nat) (P lo hi pc0 : BitVec 64) : Prop where
  /-- the registers that the way down writes, each a formula of what was there -/
  written : Written t a pc0
  /-- the registers that the system never writes are as they were before the way down -/
  rest : ∀ r, Kept r → t.regs.get? r = a.rest r
  priv : t.regs.get? .cur_privilege = some .User
  hart : t.regs.get? .hart_state = some (.HART_ACTIVE ())
  misa : t.regs.get? .misa = some 0x800000000014112F#64
  mstatus : ∃ m, t.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1 ∧
    _get_Mstatus_SXL m = 2#2 ∧ _get_Mstatus_FS m = 0#2 ∧ _get_Mstatus_VS m = 0#2
  mideleg : t.regs.get? .mideleg = some 0#64
  medeleg : t.regs.get? .medeleg = some 0#64
  mip : ∃ ip, t.regs.get? .mip = some ip ∧
    _get_Minterrupts_MTI ip = bool_to_bit (zopz0zIzJ_u (a.mtime + a.x 13) a.mtime)
  mie : ∃ mi, t.regs.get? .mie = some mi ∧ _get_Minterrupts_MTI mi = 1#1 ∧
    (a.mie = 0#64 → mi = 128#64)
  here : ∀ r ∈ [Register.minstret, .mip, .mie, .sig_meip, .sig_seip, .mcounteren, .nextPC, .mepc,
    .mtval, .mtime, .tlb] ++ Proven.xregs, t.regs.get? r ≠ none
  mcountinhibit : t.regs.get? .mcountinhibit = some 0#32
  minstretcfg : t.regs.get? .minstretcfg = some 0#64
  elp : t.regs.get? .elp = some 0#1
  mcause : ∃ c, t.regs.get? .mcause = some c
  pc : t.regs.get? .PC = some pc0
  mtvec : t.regs.get? .mtvec = some (BitVec.ofNat 64 (B + 4 * 78))
  mscratch : t.regs.get? .mscratch = some P
  satp : t.regs.get? .satp = some 0#64
  senvcfg : ∃ v, t.regs.get? .senvcfg = some v
  menvcfg : t.regs.get? .menvcfg = some 0#64
  mseccfg : t.regs.get? .mseccfg = some 0#64
  htif : t.regs.get? .htif_tohost_base = some none
  pma : t.regs.get? .pma_regions = some [ram]
  cfg : t.regs.get? .pmpcfg_n = some (openCfg8 a.cfg)
  pa : t.regs.get? .pmpaddr_n = some (openPa a.pa lo hi)
  mem : t.mem = saveOurs a.mem P a.x
  /-- the alarm: `a.mtime` is what `down` read, `a.x 13` the slice -/
  timecmp : t.regs.get? .mtimecmp = some (a.mtime + a.x 13)

theorem Entered.held {t : St} {a : A} {B : Nat} {P lo hi pc0 : BitVec 64}
    (e : Entered t a B P lo hi pc0)
    (r : Register) (h : r ∈ [Register.minstret, .sig_meip, .sig_seip, .nextPC, .mepc, .mtval]) :
    ∃ x, t.regs.get? r = some x :=
  Option.ne_none_iff_exists'.1 (e.here r (List.mem_append_left _ (by revert h; simp; grind)))

/-- With slice 0 the timer is pending at once: the step that leaves User mode exists. -/
theorem Entered.timer {t : St} {a : A} {B : Nat} {P lo hi pc0 : BitVec 64}
    (e : Entered t a B P lo hi pc0)
    (al : B % 4 = 0) (top : B + 4 * 78 < 2 ^ 64) (z : a.x 13 = 0#64) :
    ∃ w, StepTo t w ∧ w.regs.get? .cur_privilege = some .Machine := by
  obtain ⟨ip, hip, mtip⟩ := e.mip
  obtain ⟨mi, hmi, mtie, _⟩ := e.mie
  obtain ⟨mt, mstat, _⟩ := e.mstatus
  have due : ip.getLsbD 7 = true := bit7 ip (by
    rw [mtip, z, BitVec.add_zero]
    simp [zopz0zIzJ_u, bool_to_bit]
    rfl)
  obtain ⟨w, step, mach, _⟩ := timer_step t ip mi mt pc0 (BitVec.ofNat 64 (B + 4 * 78)) due
    (bit7 mi mtie) e.priv e.hart e.misa mstat e.mideleg hip hmi (e.held _ (by simp))
    (e.held _ (by simp)) e.mcountinhibit e.minstretcfg (e.held _ (by simp)) ⟨_, e.elp⟩ e.mcause
    (e.held _ (by simp)) (e.held _ (by simp)) (e.held _ (by simp)) e.pc e.mtvec
    (fun c => tvec_direct c (by omega) top)
  exact ⟨w, ⟨0, false, false, step⟩, mach⟩

/-- What the way back needs to know of the program's run from `t` to `u`. -/
structure Ran (lo hi : Nat) (t u : St) : Prop where
  user : User u
  rights : Rights t u
  noMPRV : NoMPRV u
  confined : Confined lo hi u
  outside : Outside lo hi t u
  present : Present t u
  noLoss : NoLoss t u
  timecmp : u.regs.get? .mtimecmp = t.regs.get? .mtimecmp
  away : DevicesOutside lo hi u

theorem Ran.refl {lo hi : Nat} {t : St} (user : User t) (noMPRV : NoMPRV t)
    (region : Confined lo hi t) (away : DevicesOutside lo hi t) : Ran lo hi t t :=
  ⟨user, .refl _, noMPRV, region, fun _ _ => rfl, fun _ h => h, fun _ h => h, rfl, away⟩

/-- one more User step that stays in User mode -/
theorem Ran.step [QuietHooks] [QuietMemory] [QuietDevices] {lo hi : Nat} {t u w : St}
    (r : Ran lo hi t u) (one : StepTo u w) (hw : User w) : Ran lo hi t w := by
  have run : UserRun 1 u w := .cons r.user one (.nil hw)
  have c := run.confined r.noMPRV r.confined
  have d := UserRun.devices run r.noMPRV r.confined r.away
  exact
    { user := hw, rights := r.rights.trans run.rights, noMPRV := c.2.1, confined := c.2.2
      outside := fun x hx => (c.1 x hx).trans (r.outside x hx)
      present := fun q h => run.present q (r.present q h)
      noLoss := fun a h => UserRun.noLoss run a (r.noLoss a h)
      timecmp := (d _ (by simp [devRegs])).trans r.timecmp
      away := r.away.move d }

/-- The whole trip. From `MStart`: 78 instructions into the box. Then, whenever the program's run
leaves User mode (a trap or an
interrupt), 58 instructions back to the caller: in Machine mode, at the
caller's return address, with its registers, with the program's registers and the reason in `P`,
and no byte changed outside the box but in `P`. -/
theorem box_trip_via [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {s : St} {a : A}
    {B : Nat} {P lo hi pc0 : BitVec 64} {v : Fin 32 → BitVec 64} (m : MStart s a B P lo hi pc0 v) (ra : (a.x 1).toNat % 4 = 0) :
    ∃ t, Via B 78 s t ∧ BoxStart lo.toNat hi.toNat t ∧ t.regs.get? .PC = some pc0 ∧
      (∀ j, xval t.regs j = v j) ∧
      Entered t a B P lo hi pc0 ∧
      (DevicesOutside lo.toNat hi.toNat t ∧ NoMPRV t ∧ Confined lo.toNat hi.toNat t) ∧
      ∀ u w, Ran lo.toNat hi.toNat t u → StepTo u w → w.regs.get? .cur_privilege ≠ some .User →
        ∃ z a', NoLoss t z ∧ Via B 58 w z ∧ Rep z a' ∧ a'.pc = a.x 1 ∧
          (∀ reg off, (reg, off) ∈ [((1 : Fin 32), 256), (2, 264), (3, 272), (4, 280),
            (8, 288), (9, 296), (18, 304), (19, 312), (20, 320), (21, 328), (22, 336),
            (23, 344), (24, 352), (25, 360), (26, 368), (27, 376)] → a'.x reg = a.x reg) ∧
          a'.mscratch = xval w.regs 31 ∧ _get_Mstatus_MIE a'.m = 0#1 ∧
          a'.m &&& keptMask = a.m &&& keptMask ∧
          z.regs.get? .cur_privilege = some .Machine ∧
          (∀ i < 64, a'.cfg[i]! = 0#8) ∧ _get_Mstatus_MPP a'.m ≠ 2#2 ∧
          (∃ cause mepc mtval, w.regs.get? .mcause = some cause ∧ w.regs.get? .mepc = some mepc ∧
            w.regs.get? .mtval = some mtval ∧ ∀ off val,
            (off, val) ∈ progWords (xval w.regs) mepc cause mtval →
            Word a'.mem (P + BitVec.ofNat 64 off).toNat val) ∧
          (∀ x, (x < lo.toNat ∨ hi.toNat ≤ x) → (x < P.toNat ∨ P.toNat + 400 ≤ x) →
            a'.mem[x]? = t.mem[x]?) ∧
          /- exactly what the way back left: memory is the program's but for `P`, `a0` the cause -/
          (∀ cause mepc mtval, w.regs.get? .mcause = some cause → w.regs.get? .mepc = some mepc →
            w.regs.get? .mtval = some mtval →
            a'.mem = saveProg w.mem P (xval w.regs) mepc cause mtval ∧ a'.x 10 = cause) ∧
          (∀ r, r ∉ upWrites → z.regs.get? r = w.regs.get? r) := by
  obtain ⟨t, sv, down, box, pc, regs, tvec, medeleg, mideleg, scratch, satp, senv, cmp, mem,
    ⟨mt, mstat, sxlt, fs, vs, mtk⟩, here, ⟨mci, mic, pmar⟩, cfg, pa, menv, msec, misa, htif, ⟨ip, hip, mtip⟩, ⟨mi, hmi, mtie⟩, hart, elpt, hcau, hkept, hwritten⟩ :=
    down_via m
  have entered : Entered t a B P lo hi pc0 :=
    { written := hwritten, rest := hkept, priv := box.user, hart := hart, misa := misa,
      mstatus := ⟨mt, mstat, box.noMPRV mt mstat, sxlt, fs, vs⟩, mideleg := mideleg,
      medeleg := medeleg, mip := ⟨ip, hip, mtip⟩, mie := ⟨mi, hmi, mtie⟩, here := here,
      mcountinhibit := mci, minstretcfg := mic, elp := elpt,
      mcause := Option.ne_none_iff_exists'.1 hcau, pc := pc, mtvec := tvec, mscratch := scratch, satp := satp,
      senvcfg := ⟨sv, senv⟩, menvcfg := menv, mseccfg := msec, htif := htif, pma := pmar,
      cfg := cfg, pa := pa, mem := mem, timecmp := cmp }
  refine ⟨t, down, box, pc, regs, entered, ⟨box.away, box.noMPRV, box.region⟩,
    fun u w run one left => ?_⟩
  have rights : Rights t u := run.rights
  have before := run.present
  obtain ⟨n1, f, b, e⟩ := one
  have uu : User u := run.user
  have r2 := @step_spec Scope.all HooksOk.all n1 f b u w (Start.all uu) e
  have medu : u.regs.get? .medeleg = some 0#64 :=
    (rights.regs _ (by simp [rightsRegs])).trans medeleg
  have midu : u.regs.get? .mideleg = some 0#64 :=
    (rights.regs _ (by simp [rightsRegs])).trans mideleg
  have off := @step_off Scope.all HooksOk.all n1 f b u w (Start.all uu) medu midu e left
  have present : Present t w := fun r h => r2.2.1.2.2.1 r (before r h)
  have rights : Rights t w := rights.trans r2.1
  have out : Outside lo.toNat hi.toNat t w := fun x hx =>
    (user_step_confined _ _ n1 f b u w uu run.noMPRV run.confined e x hx).trans (run.outside x hx)
  have get : ∀ q ∈ rightsRegs, ∀ val, t.regs.get? q = some val → w.regs.get? q = some val :=
    fun q h val e => (rights.regs q h).trans e
  have dev1 := user_step_devices _ _ n1 f b u w uu run.noMPRV run.confined run.away e
  have cmpw : w.regs.get? .mtimecmp = some (a.mtime + a.x 13) :=
    (dev1 _ (by simp [devRegs])).trans (run.timecmp.trans cmp)
  have len := length_box
  have top := m.base.top
  have al := m.base.align
  have held : ∀ r ∈ [Register.minstret, .mip, .mie, .sig_meip, .sig_seip, .mcounteren, .nextPC,
      .mepc, .mtval, .mtime, .tlb] ++ Proven.xregs, ∃ x, w.regs.get? r = some x :=
    fun r h => Option.ne_none_iff_exists'.1 (present r (here r h))
  -- the trap went to our vector
  have at_up : ∃ c, w.regs.get? .mcause = some c ∧
      w.regs.get? .PC = some (BitVec.ofNat 64 (B + 4 * 78)) := by
    rcases r2.2.2 with stayed | ⟨_, tv, c, p, h1, h2, h3, h4⟩ | ⟨h, _⟩
    · exact absurd stayed.1 left
    · rw [(run.rights.regs _ (by simp [rightsRegs])).trans tvec] at h1
      cases h1
      rw [tvec_direct c (by omega) (by omega)] at h3
      cases h3
      exact ⟨c, h2, h4⟩
    · cases off.1.1.symm.trans h
  obtain ⟨cause, hcause, hpc⟩ := at_up
  obtain ⟨ms, hms, mie0, mpp⟩ := off.1.2.1
  have same : ms &&& trapMask = mt &&& trapMask := by
    have h := rights.mstatus
    rw [hms, mstat] at h
    exact Option.some.inj h
  have mprv0 : _get_Mstatus_MPRV ms = 0#1 :=
    (field same 17 17 (by decide)).trans (box.noMPRV mt mstat)
  have sxl : _get_Mstatus_SXL ms = 2#2 := (field same 35 34 (by decide)).trans sxlt
  have msk : ms &&& keptMask = a.m &&& keptMask := by
    have e : keptMask = trapMask &&& keptMask := by decide
    rw [← mtk]
    conv => lhs; rw [e, ← BitVec.and_assoc, same]
    conv => rhs; rw [e, ← BitVec.and_assoc]
  obtain ⟨mepc, hmepc⟩ := held .mepc (by simp)
  obtain ⟨mtval, hmtval⟩ := held .mtval (by simp)
  obtain ⟨mtime, hmtime⟩ := held .mtime (by simp)
  obtain ⟨tlb, htlb⟩ := held .tlb (by simp)
  obtain ⟨mip, hmip⟩ := held .mip (by simp)
  obtain ⟨mie, hmie⟩ := held .mie (by simp)
  obtain ⟨count, hcount⟩ := held .minstret (by simp)
  obtain ⟨cnten, hcnten⟩ := held .mcounteren (by simp)
  have xs : Proven.xpresent w.regs := fun r h => by
    obtain ⟨x, e⟩ := held r (List.mem_append_right _ h)
    rw [Std.ExtDHashMap.contains_eq_isSome_get?, e]; rfl
  let a' : A :=
    { m := ms, pc := BitVec.ofNat 64 (B + 4 * 78), x := xval w.regs, mem := w.mem,
      mscratch := P, mtvec := BitVec.ofNat 64 (B + 4 * 78), medeleg := 0#64, mideleg := 0#64,
      satp := 0#64, senvcfg := sv, mepc := mepc, mcause := cause, mtval := mtval,
      mtime := mtime, mtimecmp := a.mtime + a.x 13, cfg := openCfg8 a.cfg,
      pa := openPa a.pa lo hi, tlb := tlb, mip := mip, mie := mie,
      minstret := count, mcounteren := cnten, rest := fun r => w.regs.get? r }
  have rep : Rep w a' := by
    refine ⟨⟨⟨off.1.1, off.2, get _ (by simp [rightsRegs]) _ misa, hms, mie0, mprv0, sxl,
      get _ (by simp [rightsRegs]) _ mci, get _ (by simp [rightsRegs]) _ mic,
      held .minstret (by simp), ⟨_, get _ (by simp [rightsRegs]) _ mideleg⟩, held .mip (by simp),
      held .mie (by simp), held .sig_meip (by simp), held .sig_seip (by simp), off.1.2.2,
      get _ (by simp [rightsRegs]) _ msec, get _ (by simp [rightsRegs]) _ htif,
      get _ (by simp [rightsRegs]) _ pmar, xs⟩, fun _ => rfl, rfl,
      get _ (by simp [rightsRegs]) _ scratch, get _ (by simp [rightsRegs]) _ tvec,
      get _ (by simp [rightsRegs]) _ medeleg, get _ (by simp [rightsRegs]) _ mideleg,
      get _ (by simp [rightsRegs]) _ satp, get _ (by simp [rightsRegs]) _ senv, hmepc, hcause,
      hmtval, hmtime, cmpw, get _ (by simp [rightsRegs]) _ cfg,
      get _ (by simp [rightsRegs]) _ pa, get _ (by simp [rightsRegs]) _ menv, htlb, hmip, hmie,
      hcnten, hcount, held .nextPC (by simp), fun _ _ => rfl⟩, hpc⟩
  have off16 : ∀ i < 16, a.cfg[i]! = 0#8 := fun i h => m.off i (by omega)
  have lo4 := four m.lo4
  have hi4 := four m.hi4
  have lt4 : (lo >>> 2).toNat < (hi >>> 2).toNat := by have := m.lt; omega
  have apart : B + 4 * boxCode.length ≤ 4 * (lo >>> 2).toNat ∨ 4 * (hi >>> 2).toNat ≤ B := by
    rw [lo4, hi4]; exact m.codeOut
  have gate : Gate (lo >>> 2) (hi >>> 2) (openCfg8 a.cfg) (openPa a.pa lo hi) := by
    unfold openCfg8 openPa; exact open_gate a lo hi off16 lt4
  have area := m.area
  have p_out : ∀ x, P.toNat ≤ x → x < P.toNat + 400 → x < lo.toNat ∨ hi.toNat ≤ x := by
    intro x h1 h2
    have q := area.apart
    rw [lo4, hi4] at q
    omega
  have code : CodeAt w.mem B := fun k hk i hi4' => by
    have out' : B + 4 * k + i < lo.toNat ∨ hi.toNat ≤ B + 4 * k + i := by
      have := m.codeOut; omega
    rw [out _ out', mem]
    exact saveOurs_code area m.code k hk i hi4'
  have saved : ∀ reg off, (reg, off) ∈ [((1 : Fin 32), 256), (2, 264), (3, 272), (4, 280),
      (8, 288), (9, 296), (18, 304), (19, 312), (20, 320), (21, 328), (22, 336), (23, 344),
      (24, 352), (25, 360), (26, 368), (27, 376)] → off + 8 ≤ 400 →
      Word w.mem (P + BitVec.ofNat 64 off).toNat (a.x reg) := by
    intro reg off h le i hi8
    have n := off_toNat area.top off (by omega)
    rw [out _ (p_out _ (by omega) (by omega)), mem]
    exact saved_word a.mem P a.x area.top reg off h i hi8
  obtain ⟨z, up, rz⟩ := up_run (a := a') (o := a.x) rep m.base code rfl gate apart P area rfl ra
    (saved 1 256 (by simp) (by decide)) (saved 2 264 (by simp) (by decide))
    (saved 3 272 (by simp) (by decide)) (saved 4 280 (by simp) (by decide))
    (saved 8 288 (by simp) (by decide)) (saved 9 296 (by simp) (by decide))
    (saved 18 304 (by simp) (by decide)) (saved 19 312 (by simp) (by decide))
    (saved 20 320 (by simp) (by decide)) (saved 21 328 (by simp) (by decide))
    (saved 22 336 (by simp) (by decide)) (saved 23 344 (by simp) (by decide))
    (saved 24 352 (by simp) (by decide)) (saved 25 360 (by simp) (by decide))
    (saved 26 368 (by simp) (by decide)) (saved 27 376 (by simp) (by decide))
  have words : ∀ off val, (off, val) ∈ progWords (xval w.regs) mepc cause mtval →
      Word (saveProg w.mem P (xval w.regs) mepc cause mtval) (P + BitVec.ofNat 64 off).toNat val :=
    fun off val h => prog_word w.mem P (xval w.regs) mepc cause mtval area.top off val h
  have closed : ∀ i < 64, (set8 (openCfg8 a.cfg) 0 0#8 0#8)[i]! = 0#8 := by
    intro i hi
    by_cases low : i < 16
    · exact gate_closed gate i low
    · unfold openCfg8
      rw [set8_far _ 0 _ _ i (by omega), set8_far _ 0 _ _ i (by omega),
        set8_far _ 8 _ _ i (by omega), set8_far _ 0 _ _ i (by omega)]
      exact m.off i hi
  have keeps8 : ∀ (mm : Bytes) (k : Nat) v' (y : Nat), (mm[y]?).isSome = true →
      ((put8 mm k v')[y]?).isSome = true := fun mm k v' y h => by
    rw [get_put8]; split
    · rfl
    · exact h
  have noLoss : NoLoss t z := fun y h => by
    have hw : (w.mem[y]?).isSome = true := r2.2.1.2.2.2 y (run.noLoss y h)
    rw [rz.1.mem]
    show ((saveProg w.mem P _ _ _ _)[y]?).isSome = true
    unfold saveProg
    repeat' apply keeps8
    exact hw
  refine ⟨z, _, noLoss, up, rz, rfl, ?_, rfl, mie0, msk, rz.1.mach.priv,
    closed, mpp,
    ⟨cause, mepc, mtval, hcause, hmepc, hmtval, words⟩, fun x h1 h2 => ?_,
    fun c e t c1 e1 t1 => ?_, fun r kr => rep.same_but rz rfl r kr⟩
  · intro reg off h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [upRegs, upd]
  · change (saveProg w.mem P _ _ _ _)[x]? = _
    have outside : ∀ k v' (mm : Bytes), k + 8 ≤ 400 →
        (put8 mm (P + BitVec.ofNat 64 k).toNat v')[x]? = mm[x]? := by
      intro k v' mm hk
      have n := off_toNat area.top k (by omega)
      rw [get_put8, if_neg (by omega)]
    unfold saveProg
    simp (discharger := decide) only [outside]
    exact out x h1
  · cases hcause.symm.trans c1
    cases hmepc.symm.trans e1
    cases hmtval.symm.trans t1
    refine ⟨rfl, ?_⟩
    simp [upRegs, upd]
    rfl

/-- (from `box_trip_via`) The whole trip. From `MStart`: 78 instructions into the box. Then, whenever the program's run
leaves User mode (a trap or an
interrupt), 58 instructions back to the caller: in Machine mode, at the
caller's return address, with its registers, with the program's registers and the reason in `P`,
and no byte changed outside the box but in `P`. -/
theorem box_trip [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {s : St} {a : A}
    {B : Nat} {P lo hi pc0 : BitVec 64} {v : Fin 32 → BitVec 64} (m : MStart s a B P lo hi pc0 v) (ra : (a.x 1).toNat % 4 = 0) :
    ∃ t, Steps 78 s t ∧ BoxStart lo.toNat hi.toNat t ∧ t.regs.get? .PC = some pc0 ∧
      (∀ j, xval t.regs j = v j) ∧
      Entered t a B P lo hi pc0 ∧
      ∀ k u w, UserRun k t u → StepTo u w → w.regs.get? .cur_privilege ≠ some .User →
        ∃ z a', Steps 58 w z ∧ Rep z a' ∧ a'.pc = a.x 1 ∧
          (∀ reg off, (reg, off) ∈ [((1 : Fin 32), 256), (2, 264), (3, 272), (4, 280),
            (8, 288), (9, 296), (18, 304), (19, 312), (20, 320), (21, 328), (22, 336),
            (23, 344), (24, 352), (25, 360), (26, 368), (27, 376)] → a'.x reg = a.x reg) ∧
          a'.mscratch = xval w.regs 31 ∧ _get_Mstatus_MIE a'.m = 0#1 ∧
          a'.m &&& keptMask = a.m &&& keptMask ∧
          z.regs.get? .cur_privilege = some .Machine ∧
          (∀ i < 64, a'.cfg[i]! = 0#8) ∧ _get_Mstatus_MPP a'.m ≠ 2#2 ∧
          (∃ cause mepc mtval, w.regs.get? .mcause = some cause ∧ w.regs.get? .mepc = some mepc ∧
            w.regs.get? .mtval = some mtval ∧ ∀ off val,
            (off, val) ∈ progWords (xval w.regs) mepc cause mtval →
            Word a'.mem (P + BitVec.ofNat 64 off).toNat val) ∧
          (∀ x, (x < lo.toNat ∨ hi.toNat ≤ x) → (x < P.toNat ∨ P.toNat + 400 ≤ x) →
            a'.mem[x]? = t.mem[x]?)  := by
  obtain ⟨t, down, box, pc, regs, entered, _, next⟩ := box_trip_via m ra
  refine ⟨t, down.steps, box, pc, regs, entered, fun k u w run one left => ?_⟩
  have ran : Ran lo.toNat hi.toNat t u := by
    have c := run.confined box.noMPRV box.region
    have d := UserRun.devices run box.noMPRV box.region box.away
    exact ⟨run.last, run.rights, c.2.1, c.2.2, c.1, run.present, UserRun.noLoss run,
      d _ (by simp [devRegs]), box.away.move d⟩
  obtain ⟨z, a', _, up, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩ := next u w ran one left
  exact ⟨z, a', up.steps, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

end Restricted
