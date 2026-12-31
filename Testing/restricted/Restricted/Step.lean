/- One step of the model, begun in User mode. -/
import Restricted.Execute
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.fetch_bytes

/- The fetch passes its width on; both callers give 2 or 4. -/
set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.fetch_bytes [Scope] [HooksOk] {s0 : St} (h0 : Start s0)
    (start granule : BitVec 64) (w : Nat) (small : Scope.par = true → Small w) :
    K s0 (_root_.LeanRV64D.Functions.fetch_bytes start granule w) := by
  unfold _root_.LeanRV64D.Functions.fetch_bytes
  repeat' first
    | refine K_throw_bind _ ?_ _
    | keeps_step

set_option maxHeartbeats 0 in
keeps_closure LeanRV64D.Functions.run_hart_active

keeps_closure LeanRV64D.Functions.should_inc_minstret
keeps_closure LeanRV64D.Functions.shouldWakeForInterrupt
keeps_closure LeanRV64D.Functions.exception_delegatee

/-- The window that is all of memory: nothing about memory is claimed. -/
@[reducible] def Scope.all : Scope := ⟨false, 0, 0, false, fun h => h, false, fun h => h⟩

theorem Start.all {s : St} (u : User s) : @Start Scope.all s :=
  @Start.mk Scope.all s u (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)

theorem HooksOk.all [QuietHooks] : @HooksOk Scope.all :=
  @HooksOk.of Scope.all _ (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)


/- Reading a run backwards: what must have happened if it ended `.ok`. -/

theorem pure_ok {α} {a b : α} {s t : St} (h : (pure a : SailM α) s = .ok b t) : a = b ∧ s = t := by
  cases h; exact ⟨rfl, rfl⟩

def set (s : St) (r : Register) (v : RegisterType r) : St := { s with regs := s.regs.insert r v }

theorem writeReg_ok {r : Register} {v : RegisterType r} {s t : St} {u : PUnit}
    (h : (writeReg r v : SailM PUnit) s = .ok u t) : t = set s r v := by
  cases h; rfl

theorem get_set (s : St) (r q : Register) (v : RegisterType r) :
    (set s r v).regs.get? q = if h : r = q then some (h ▸ v) else s.regs.get? q := by
  change (s.regs.insert r v).get? q = _
  rw [Std.ExtDHashMap.get?_insert]
  by_cases h : r = q
  · subst h; simp
  · simp [h]

theorem get_set_ne {s : St} {r q : Register} {v : RegisterType r} (h : r ≠ q) :
    (set s r v).regs.get? q = s.regs.get? q := by
  rw [get_set, dif_neg h]

theorem get_set_eq (s : St) (r : Register) (v : RegisterType r) :
    (set s r v).regs.get? r = some v := by
  rw [get_set, dif_pos rfl]

/-- What a proved `K` gives for one successful run. -/
theorem same_of_K [Scope] {α} [Post α] {s0 s t : St} {x : SailM α} {a : α} (hk : K s0 x)
    (hs : Same s0 s) (h : x s = .ok a t) : Same s0 t ∧ Post.P a := by
  have := hk.1 s hs
  rw [h] at this; exact this

theorem still_of_eq {α} {x : SailM α} {s t : St} {a : α} (hx : Still x) (h : x s = .ok a t) :
    t.regs = s.regs ∧ t.mem = s.mem := by
  have := hx s
  rw [h] at this; exact this

/- The trap. -/

/-- What the trap itself may change in mstatus: SIE 1, MIE 3, SPIE 5, MPIE 7, SPP 8, MPP 11-12,
SPELP 23, MPELP 41. Also left out: FS, VS, SD (see `execMask`). -/
def trapMask : BitVec 64 := execMask &&& ~~~((1#64 <<< 1) ||| (1#64 <<< 3) ||| (1#64 <<< 5)
  ||| (1#64 <<< 7) ||| (1#64 <<< 8) ||| (3#64 <<< 11) ||| (1#64 <<< 23) ||| (1#64 <<< 41))

/-- Registers no step begun in User mode changes, trap or not. -/
def rightsRegs : List Register :=
  [.pma_regions, .mcountinhibit, .minstretcfg, .mtvec, .stvec, .medeleg, .mideleg, .satp, .pmpcfg_n, .pmpaddr_n, .misa, .mie, .mcounteren,
   .scounteren, .menvcfg, .senvcfg, .mseccfg, .mscratch, .sscratch, .mstateen0, .mstateen1,
   .mstateen2, .mstateen3, .sstateen0, .sstateen1, .sstateen2, .sstateen3, .htif_tohost_base]

structure Frame [Scope] (s t : St) : Prop where
  regs : ∀ r ∈ rightsRegs, t.regs.get? r = s.regs.get? r
  hart : t.regs.get? .hart_state = s.regs.get? .hart_state
  mstatus : (t.regs.get? .mstatus).map (· &&& trapMask) = (s.regs.get? .mstatus).map (· &&& trapMask)
  mem : MemOk s t

theorem Frame.refl [Scope] (s : St) : Frame s s := ⟨fun _ _ => rfl, rfl, rfl, .refl s⟩

theorem Frame.trans [Scope] {a b c : St} (h : Frame a b) (g : Frame b c) : Frame a c :=
  ⟨fun r hr => (g.regs r hr).trans (h.regs r hr), g.hart.trans h.hart, g.mstatus.trans h.mstatus,
    h.mem.trans g.mem⟩

theorem Frame.of_regs [Scope] {s t : St} (h : t.regs = s.regs ∧ t.mem = s.mem) : Frame s t :=
  ⟨fun _ _ => by rw [h.1], by rw [h.1], by rw [h.1], .of_eq h.2 h.1⟩

theorem trap_and (x : BitVec 64) : x &&& execMask &&& trapMask = x &&& trapMask := by
  have : execMask &&& trapMask = trapMask := by decide
  rw [BitVec.and_assoc, this]

theorem Frame.of_same [Scope] {s t : St} (h : Same s t) : Frame s t := by
  refine ⟨fun r hr => h.regs r ?_, h.regs _ (by simp [fixedRegs]), ?_, h.mem⟩
  · revert hr; simp [rightsRegs, fixedRegs]; grind
  · have := congrArg (Option.map (· &&& trapMask)) h.mstatus
    simpa [Option.map_map, Function.comp_def, trap_and] using this

/-- Writing a register that holds no rights. -/
theorem Frame.set [Scope] (s : St) (r : Register) (v : RegisterType r) (h1 : r ∉ rightsRegs)
    (h2 : r ≠ .hart_state) (h3 : r ≠ .mstatus) (h4 : r ∉ devRegs := by decide) :
    Frame s (set s r v) :=
  ⟨fun q hq => get_set_ne (fun e => h1 (e ▸ hq)), get_set_ne h2, by rw [get_set_ne h3],
    .write s r v (fun _ => h4)⟩

/-- Writing mstatus with only the trap's own bits different. -/
theorem Frame.mstatus_set [Scope] (s : St) (v w : BitVec 64) (hv : s.regs.get? .mstatus = some v)
    (h : w &&& trapMask = v &&& trapMask) : Frame s (Restricted.set s .mstatus w) := by
  refine ⟨fun q hq => get_set_ne (fun e => ?_), get_set_ne (by decide), ?_,
    .write s .mstatus w (fun _ => by decide)⟩
  · subst e; simp [rightsRegs] at hq
  · rw [get_set_eq, hv]; exact congrArg some h

theorem upd_trap (v : BitVec 64) (s n : Nat) (y : BitVec n)
    (h : ((BitVec.allOnes n).zeroExtend 64 <<< s) &&& trapMask = 0#64) :
    Sail.BitVec.updateSubrange' v s n y &&& trapMask = v &&& trapMask := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrArg (fun z => z.getLsbD i) h
  have hy : n ≤ i - s → y.getLsbD (i - s) = false := fun hn => BitVec.getLsbD_of_ge y _ hn
  simp only [Sail.BitVec.updateSubrange', BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, BitVec.truncate_eq_setWidth, BitVec.getLsbD_zero] at e ⊢
  cases hm : trapMask.getLsbD i
  · simp
  · rw [hm] at e
    grind

theorem name_mcause (v : BitVec 64) : Still (csr_name_write_callback "mcause" v) := fun _ => ⟨rfl, rfl⟩
theorem name_mtval (v : BitVec 64) : Still (csr_name_write_callback "mtval" v) := fun _ => ⟨rfl, rfl⟩
theorem name_mepc (v : BitVec 64) : Still (csr_name_write_callback "mepc" v) := fun _ => ⟨rfl, rfl⟩
theorem name_scause (v : BitVec 64) : Still (csr_name_write_callback "scause" v) := fun _ => ⟨rfl, rfl⟩
theorem name_stval (v : BitVec 64) : Still (csr_name_write_callback "stval" v) := fun _ => ⟨rfl, rfl⟩
theorem name_sepc (v : BitVec 64) : Still (csr_name_write_callback "sepc" v) := fun _ => ⟨rfl, rfl⟩
theorem name_mstatus (v : BitVec 64) :
    Still (long_csr_write_callback "mstatus" "mstatush" v) := fun _ => ⟨rfl, rfl⟩

theorem still_read (r : Register) : Still (readReg r : SailM _) := by
  intro s
  cases h : (readReg r : SailM _) s with
  | ok a t => rw [(readReg_ok h).1]; exact ⟨rfl, rfl⟩
  | error e t =>
    change PreSail.readReg r s = _ at h
    simp only [PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at h
    cases hr : s.regs.get? r <;> rw [hr] at h <;> cases h <;> exact ⟨rfl, rfl⟩

theorem still_track (p : Privilege) (i : Bool) (c : BitVec 6) : Still (track_trap p i c) := by
  unfold track_trap
  refine still_bind (still_read _) (fun v => still_bind (name_mstatus v) (fun _ => ?_))
  refine still_bind ?_ (fun _ => still_pure _)
  cases p <;> dsimp only
  case Supervisor =>
    exact still_bind (still_read _) (fun _ => still_bind (name_scause _) (fun _ =>
      still_bind (still_read _) (fun _ => still_bind (name_stval _) (fun _ =>
      still_bind (still_read _) (fun _ => name_sepc _)))))
  case Machine =>
    exact still_bind (still_read _) (fun _ => still_bind (name_mcause _) (fun _ =>
      still_bind (still_read _) (fun _ => still_bind (name_mtval _) (fun _ =>
      still_bind (still_read _) (fun _ => name_mepc _)))))
  all_goals exact still_throw _

/- One step at a time, keeping only what is needed about the next state. -/

theorem rd_ok {β} {r : Register} {g : RegisterType r → SailM β} {s t : St} {b : β}
    (h : ((readReg r : SailM _) >>= g) s = .ok b t) :
    ∃ a, s.regs.get? r = some a ∧ g a s = .ok b t := by
  obtain ⟨a, s1, h1, h2⟩ := bind_ok (x := (readReg r : SailM _)) h
  obtain ⟨e, hv⟩ := readReg_ok h1
  subst e
  exact ⟨a, hv, h2⟩

/-- A write to a register that holds no rights. -/
theorem wr_ok [Scope] {β} {r : Register} {v : RegisterType r} {g : PUnit → SailM β} {s t : St} {b : β}
    (h : ((writeReg r v : SailM _) >>= g) s = .ok b t) (h1 : r ∉ rightsRegs)
    (h2 : r ≠ .hart_state) (h3 : r ≠ .mstatus) (h4 : r ∉ devRegs := by decide) :
    ∃ s1, Frame s s1 ∧ s1.regs.get? r = some v ∧ (∀ q, r ≠ q → s1.regs.get? q = s.regs.get? q) ∧
      g () s1 = .ok b t := by
  obtain ⟨_, s1, e, h⟩ := bind_ok (x := (writeReg r v : SailM _)) h
  have e := writeReg_ok e
  subst e
  exact ⟨_, Frame.set _ _ _ h1 h2 h3 h4, get_set_eq _ _ _, fun q hq => get_set_ne hq, h⟩

/-- A write to mstatus that changes only the trap's own bits. -/
theorem ms_ok [Scope] {β} {w v : BitVec 64} {g : PUnit → SailM β} {s t : St} {b : β}
    (h : ((writeReg .mstatus w : SailM _) >>= g) s = .ok b t) (hv : s.regs.get? .mstatus = some v)
    (hw : w &&& trapMask = v &&& trapMask) :
    ∃ s1, Frame s s1 ∧ s1.regs.get? .mstatus = some w ∧
      (∀ q, Register.mstatus ≠ q → s1.regs.get? q = s.regs.get? q) ∧ g () s1 = .ok b t := by
  obtain ⟨_, s1, e, h⟩ := bind_ok (x := (writeReg .mstatus w : SailM _)) h
  have e := writeReg_ok e
  subst e
  exact ⟨_, Frame.mstatus_set _ _ _ hv hw, get_set_eq _ _ _, fun q hq => get_set_ne hq, h⟩

theorem error_not_ok {α} {f : String} {l : Int} {m : String} {s t : St} {a : α} :
    (internal_error f l m : SailM α) s ≠ .ok a t := by
  intro h; cases h

/- Each of the trap's updates of mstatus keeps `trapMask`. -/
theorem upd_trap' (v : BitVec 64) (hi lo : Nat) (y : BitVec (hi - lo + 1))
    (h : ((BitVec.allOnes (hi - lo + 1)).zeroExtend 64 <<< lo) &&& trapMask = 0#64) :
    Sail.BitVec.updateSubrange v hi lo y &&& trapMask = v &&& trapMask :=
  upd_trap v lo _ y h

/-- The program counter `pc` is the one mtvec gives for the cause now in mcause. -/
def ToM (s t : St) (pc : BitVec 64) : Prop :=
  t.regs.get? .cur_privilege = some .Machine ∧ ∃ v c, s.regs.get? .mtvec = some v ∧
    t.regs.get? .mcause = some c ∧ tvec_addr v c = some pc

def ToS (s t : St) (pc : BitVec 64) : Prop :=
  t.regs.get? .cur_privilege = some .Supervisor ∧ ∃ v c, s.regs.get? .stvec = some v ∧
    t.regs.get? .scause = some c ∧ tvec_addr v c = some pc

theorem vector_M {c pc : BitVec 64} {s t : St}
    (h : prepare_trap_vector .Machine c s = .ok pc t) :
    t = s ∧ ∃ v, s.regs.get? .mtvec = some v ∧ tvec_addr v c = some pc := by
  unfold prepare_trap_vector at h
  dsimp only at h
  obtain ⟨m, hm, h⟩ := rd_ok h
  cases e : tvec_addr _ c with
  | none => rw [e] at h; exact absurd h error_not_ok
  | some x =>
    rw [e] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, _, hm, e⟩

theorem vector_S {c pc : BitVec 64} {s t : St}
    (h : prepare_trap_vector .Supervisor c s = .ok pc t) :
    t = s ∧ ∃ v, s.regs.get? .stvec = some v ∧ tvec_addr v c = some pc := by
  unfold prepare_trap_vector at h
  dsimp only at h
  obtain ⟨m, hm, h⟩ := rd_ok h
  cases e : tvec_addr _ c with
  | none => rw [e] at h; exact absurd h error_not_ok
  | some x =>
    rw [e] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, _, hm, e⟩

/-- Saving the landing pad state writes mstatus SPELP or MPELP, and elp. -/
theorem elp_spec [Scope] {p : Privilege} {s t : St} {u : Unit}
    (h : zicfilp_preserve_elp_on_trap p s = .ok u t) :
    Frame s t ∧ t.regs.get? .cur_privilege = s.regs.get? .cur_privilege := by
  unfold zicfilp_preserve_elp_on_trap reset_elp at h
  cases p <;> simp only [bind_assoc] at h
  case Machine =>
    obtain ⟨v, hv, h⟩ := rd_ok h
    obtain ⟨e, _, h⟩ := rd_ok h
    obtain ⟨s1, f1, _, o1, h⟩ := ms_ok h hv (upd_trap' _ 41 41 _ (by decide))
    have e := writeReg_ok h
    subst e
    refine ⟨f1.trans (Frame.set _ _ _ (by decide) (by decide) (by decide)), ?_⟩
    rw [get_set_ne (by decide), o1 _ (by decide)]
  case Supervisor =>
    obtain ⟨v, hv, h⟩ := rd_ok h
    obtain ⟨e, _, h⟩ := rd_ok h
    obtain ⟨s1, f1, _, o1, h⟩ := ms_ok h hv (upd_trap' _ 23 23 _ (by decide))
    have e := writeReg_ok h
    subst e
    refine ⟨f1.trans (Frame.set _ _ _ (by decide) (by decide) (by decide)), ?_⟩
    rw [get_set_ne (by decide), o1 _ (by decide)]
  all_goals
    obtain ⟨_, _, h1, _⟩ := bind_ok h
    exact absurd h1 error_not_ok

theorem still_and {x y : SailM Bool} (hx : Still x) (hy : Still y) : Still (x <&&> y) := by
  have e : (x <&&> y) = x >>= fun b => if b = true then y else pure b := by
    simp [andM, ToBool.toBool]
    congr 1
    funext b
    cases b <;> rfl
  rw [e]
  refine still_bind hx (fun b => ?_)
  split
  · exact hy
  · exact still_pure _

theorem still_ext_S : Still (currentlyEnabled .Ext_S) := by
  unfold currentlyEnabled
  refine still_and (still_pure _) (still_bind (still_read _) (fun _ =>
    still_and (still_pure _) ?_))
  unfold currentlyEnabled
  exact still_pure _

/-- The trap: whatever privilege it delegates to, it goes to that level's vector. -/
theorem trap_spec [Scope] {p : Privilege} {c : TrapCause} {pc x : BitVec 64}
    {info : Option (BitVec 64)} {ext : Option Unit} {s t : St} (hu : User s)
    (h : trap_handler p c pc info ext s = .ok x t) : Frame s t ∧ (ToM s t x ∨ ToS s t x) := by
  unfold trap_handler at h
  have noprint : (get_config_print_exception () || get_config_print_interrupt ()) = false := by
    decide
  simp only [noprint, Bool.false_eq_true, ite_false, pure_bind] at h
  -- the landing pad state
  obtain ⟨_, s1, h1, h⟩ := bind_ok
    (x := if hartSupports .Ext_Zicfilp = true then zicfilp_preserve_elp_on_trap p else pure ()) h
  have key : Frame s s1 ∧ User s1 := by
    split at h1
    · obtain ⟨f, pr⟩ := elp_spec h1
      exact ⟨f, pr.trans hu⟩
    · obtain ⟨_, rfl⟩ := pure_ok h1
      exact ⟨Frame.refl s, hu⟩
  obtain ⟨f1, u1⟩ := key
  have tm : s1.regs.get? .mtvec = s.regs.get? .mtvec := f1.regs _ (by simp [rightsRegs])
  have ts : s1.regs.get? .stvec = s.regs.get? .stvec := f1.regs _ (by simp [rightsRegs])
  cases p <;> dsimp only at h
  case Machine =>
    obtain ⟨_, _, h⟩ := rd_ok h
    obtain ⟨s2, f2, _, o2, h⟩ := wr_ok h (by decide) (by decide) (by decide)
    obtain ⟨_, _, h⟩ := rd_ok h
    obtain ⟨s3, f3, _, o3, h⟩ := wr_ok h (by decide) (by decide) (by decide)
    obtain ⟨m, hm, h⟩ := rd_ok h
    obtain ⟨m', hm', h⟩ := rd_ok h
    cases hm.symm.trans hm'
    obtain ⟨s4, f4, v4, o4, h⟩ := ms_ok h hm (upd_trap' _ 7 7 _ (by decide))
    obtain ⟨m4, hm4, h⟩ := rd_ok h
    obtain ⟨s5, f5, v5, o5, h⟩ := ms_ok h hm4 (upd_trap' _ 3 3 _ (by decide))
    obtain ⟨m5, hm5, h⟩ := rd_ok h
    obtain ⟨_, _, h⟩ := rd_ok h
    obtain ⟨s6, f6, _, o6, h⟩ := ms_ok h hm5 (upd_trap' _ 12 11 _ (by decide))
    obtain ⟨s7, f7, _, o7, h⟩ := wr_ok h (by decide) (by decide) (by decide)
    obtain ⟨s8, f8, _, o8, h⟩ := wr_ok h (by decide) (by decide) (by decide)
    obtain ⟨s9, f9, v9, o9, h⟩ := wr_ok h (by decide) (by decide) (by decide)
    obtain ⟨_, s10, k, h⟩ := bind_ok (x := track_trap _ _ _) h
    have r := still_of_eq (still_track _ _ _) k
    obtain ⟨c', hc, h⟩ := rd_ok h
    obtain ⟨e, v, hm, hv⟩ := vector_M h
    subst e
    have f : Frame s1 s9 := f2.trans (f3.trans (f4.trans (f5.trans (f6.trans
      (f7.trans (f8.trans f9))))))
    have f' : Frame s9 t := Frame.of_regs r
    refine ⟨f1.trans (f.trans f'), Or.inl ⟨?_, v, c', ?_, hc, hv⟩⟩
    · rw [r.1]; exact v9
    · rw [← tm, ← f.regs .mtvec (by simp [rightsRegs]), ← f'.regs .mtvec (by simp [rightsRegs])]
      exact hm
  case Supervisor =>
    obtain ⟨on, s2, k, h⟩ := bind_ok (x := currentlyEnabled .Ext_S) h
    have same := still_of_eq still_ext_S k
    try dsimp only at h
    obtain ⟨_, s3, k', hr⟩ := bind_ok (x := sail_assert on "no supervisor mode present for delegation") h
    clear h
    have e : s3 = s2 := by
      cases on
      · cases k'
      · cases k'; rfl
    subst e
    have g2 : Frame s1 s3 := Frame.of_regs same
    have u2 : User s3 := by unfold User; rw [same.1]; exact u1
    obtain ⟨_, _, h⟩ := rd_ok hr
    obtain ⟨s4, f4, _, o4, h⟩ := wr_ok h (by decide) (by decide) (by decide)
    obtain ⟨_, _, h⟩ := rd_ok h
    obtain ⟨s5, f5, _, o5, h⟩ := wr_ok h (by decide) (by decide) (by decide)
    obtain ⟨m, hm, h⟩ := rd_ok h
    obtain ⟨m', hm', h⟩ := rd_ok h
    cases hm.symm.trans hm'
    obtain ⟨s6, f6, _, o6, h⟩ := ms_ok h hm (upd_trap' _ 5 5 _ (by decide))
    obtain ⟨m6, hm6, h⟩ := rd_ok h
    obtain ⟨s7, f7, _, o7, h⟩ := ms_ok h hm6 (upd_trap' _ 1 1 _ (by decide))
    obtain ⟨m7, hm7, h⟩ := rd_ok h
    rw [bind_assoc] at h
    obtain ⟨q, hq, h⟩ := rd_ok h
    have user : s7.regs.get? .cur_privilege = some .User := by
      rw [o7 _ (by decide), o6 _ (by decide), o5 _ (by decide), o4 _ (by decide)]; exact u2
    cases user.symm.trans hq
    dsimp only at h
    rw [pure_bind] at h
    obtain ⟨s8, f8, _, o8, h⟩ := ms_ok h hm7 (upd_trap' _ 8 8 _ (by decide))
    obtain ⟨s9, f9, _, o9, h⟩ := wr_ok h (by decide) (by decide) (by decide)
    obtain ⟨s10, f10, _, o10, h⟩ := wr_ok h (by decide) (by decide) (by decide)
    obtain ⟨s11, f11, v11, o11, h⟩ := wr_ok h (by decide) (by decide) (by decide)
    obtain ⟨_, s12, k, h⟩ := bind_ok (x := track_trap _ _ _) h
    have r := still_of_eq (still_track _ _ _) k
    obtain ⟨c', hc, h⟩ := rd_ok h
    obtain ⟨e, v, hm, hv⟩ := vector_S h
    subst e
    have f : Frame s3 s11 := f4.trans (f5.trans (f6.trans (f7.trans (f8.trans
      (f9.trans (f10.trans f11))))))
    have f' : Frame s11 t := Frame.of_regs r
    refine ⟨f1.trans (g2.trans (f.trans f')), Or.inr ⟨?_, v, c', ?_, hc, hv⟩⟩
    · rw [r.1]; exact v11
    · rw [← ts, ← g2.regs .stvec (by simp [rightsRegs]), ← f.regs .stvec (by simp [rightsRegs]),
        ← f'.regs .stvec (by simp [rightsRegs])]
      exact hm
  all_goals exact absurd h error_not_ok

end Restricted
