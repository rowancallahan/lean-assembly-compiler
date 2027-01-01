/- The statements about one step of the model begun in User mode. -/
import Restricted.Step
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

/-- Rights registers and the trap's part of mstatus, without the hart's run state. -/
structure Rights (s t : St) : Prop where
  regs : ∀ r ∈ rightsRegs, t.regs.get? r = s.regs.get? r
  mstatus : (t.regs.get? .mstatus).map (· &&& trapMask) = (s.regs.get? .mstatus).map (· &&& trapMask)

theorem Rights.of_frame [Scope] {s t : St} (h : Frame s t) : Rights s t := ⟨h.regs, h.mstatus⟩

theorem Rights.refl (s : St) : Rights s s := ⟨fun _ _ => rfl, rfl⟩

theorem Rights.trans {a b c : St} (h : Rights a b) (g : Rights b c) : Rights a c :=
  ⟨fun r hr => (g.regs r hr).trans (h.regs r hr), g.mstatus.trans h.mstatus⟩

/-- Still in User mode, mstatus as before but for FS, VS, SD, and the saved trap addresses
`mepc`, `sepc` as before. -/
def Stayed (s t : St) : Prop :=
  t.regs.get? .cur_privilege = some .User ∧
  (t.regs.get? .mstatus).map (· &&& execMask) = (s.regs.get? .mstatus).map (· &&& execMask) ∧
  t.regs.get? .mepc = s.regs.get? .mepc ∧ t.regs.get? .sepc = s.regs.get? .sepc

theorem Stayed.of_same [Scope] {s t : St} (h : Same s t) (u : User s) : Stayed s t :=
  ⟨(h.regs _ (by simp [fixedRegs])).trans u, h.mstatus, h.regs _ (by simp [fixedRegs]),
    h.regs _ (by simp [fixedRegs])⟩

/-- Trapped to Machine mode, with `reg` the program counter (`nextPC` inside the step, `PC` after). -/
def TrappedM (reg : Register) (s t : St) : Prop :=
  t.regs.get? .cur_privilege = some .Machine ∧ ∃ v c pc, s.regs.get? .mtvec = some v ∧
    t.regs.get? .mcause = some c ∧ tvec_addr v c = some pc ∧ t.regs.get? reg = (by
      exact if h : reg = .nextPC then some (h ▸ pc) else if h : reg = .PC then some (h ▸ pc) else none)

/- The two program counters, written out. -/
def AtM (s t : St) (now : Option (BitVec 64)) : Prop :=
  t.regs.get? .cur_privilege = some .Machine ∧ ∃ v c pc, s.regs.get? .mtvec = some v ∧
    t.regs.get? .mcause = some c ∧ tvec_addr v c = some pc ∧ now = some pc

def AtS (s t : St) (now : Option (BitVec 64)) : Prop :=
  t.regs.get? .cur_privilege = some .Supervisor ∧ ∃ v c pc, s.regs.get? .stvec = some v ∧
    t.regs.get? .scause = some c ∧ tvec_addr v c = some pc ∧ now = some pc

def NextTrap (s t : St) : Prop :=
  AtM s t (t.regs.get? .nextPC) ∨ AtS s t (t.regs.get? .nextPC)

theorem set_next_pc_ok {x : BitVec 64} {s t : St} {u : Unit} (h : set_next_pc x s = .ok u t) :
    t = set s .nextPC x := by
  cases h; rfl

/-- After the trap, the vector goes into `nextPC`. -/
theorem then_next [Scope] {x : BitVec 64} {s s1 t : St} {u : Unit} (f : Frame s s1)
    (to : ToM s s1 x ∨ ToS s s1 x) (h : set_next_pc x s1 = .ok u t) :
    Frame s t ∧ NextTrap s t := by
  have e := set_next_pc_ok h
  subst e
  refine ⟨f.trans (Frame.set _ _ _ (by decide) (by decide) (by decide)), ?_⟩
  rcases to with ⟨p, v, c, a, b, d⟩ | ⟨p, v, c, a, b, d⟩
  · exact Or.inl ⟨(get_set_ne (by decide)).trans p, v, c, x, a, (get_set_ne (by decide)).trans b,
      d, get_set_eq _ _ _⟩
  · exact Or.inr ⟨(get_set_ne (by decide)).trans p, v, c, x, a, (get_set_ne (by decide)).trans b,
      d, get_set_eq _ _ _⟩

theorem exception_spec [Scope] [HooksOk] {e : sync_exception} {pc x : BitVec 64} {s t : St}
    (h0 : Start s)
    (h : exception_handler .User e pc s = .ok x t) : Frame s t ∧ (ToM s t x ∨ ToS s t x) := by
  unfold exception_handler at h
  obtain ⟨d, s1, k, h⟩ := bind_ok (x := exception_delegatee _ _) h
  have u := h0.user
  have same := (same_of_K (keeps.LeanRV64D.Functions.exception_delegatee h0 _ _)
    (Same.rfl' s) k).1
  have noprint : get_config_print_exception () = false := by decide
  simp only [noprint, Bool.false_eq_true, ite_false, pure_bind] at h
  have u1 : User s1 := (same.regs _ (by simp [fixedRegs])).trans u
  obtain ⟨f, to⟩ := trap_spec u1 h
  refine ⟨(Frame.of_same same).trans f, ?_⟩
  rcases to with ⟨p, v, c, a, b, q⟩ | ⟨p, v, c, a, b, q⟩
  · exact Or.inl ⟨p, v, c, (same.regs _ (by simp [fixedRegs])).symm.trans a, b, q⟩
  · exact Or.inr ⟨p, v, c, (same.regs _ (by simp [fixedRegs])).symm.trans a, b, q⟩

theorem handle_exception_spec [Scope] [HooksOk] {tv : BitVec 64} {e : ExceptionType} {s t : St}
    {r : Unit} (h0 : Start s) (h : handle_exception tv e s = .ok r t) :
    Frame s t ∧ NextTrap s t := by
  have u := h0.user
  unfold handle_exception at h
  obtain ⟨p, hp, h⟩ := rd_ok h
  cases u.symm.trans hp
  obtain ⟨pc, _, h⟩ := rd_ok h
  obtain ⟨x, s1, k, h⟩ := bind_ok (x := exception_handler _ _ _) h
  obtain ⟨f, to⟩ := exception_spec h0 k
  exact then_next f to h

theorem handle_interrupt_spec [Scope] {i : InterruptType} {p : Privilege} {s t : St}
    {r : Unit} (u : User s) (h : handle_interrupt i p s = .ok r t) :
    Frame s t ∧ NextTrap s t := by
  unfold handle_interrupt at h
  obtain ⟨pc, _, h⟩ := rd_ok h
  obtain ⟨x, s1, k, h⟩ := bind_ok (x := trap_handler _ _ _ _ _) h
  obtain ⟨f, to⟩ := trap_spec u k
  exact then_next f to h

/-- Leaving or staying in a wait: nothing changes but, when the hart wakes, `hart_state`. -/
theorem waiting_spec [Scope] [HooksOk] {n : Nat} {wr : WaitReason} {bits : BitVec 32} {ex : Bool}
    {s t : St} {sv : Step} (h0 : Start s) (h : run_hart_waiting n wr bits ex s = .ok sv t) :
    ((∃ w, sv = .Step_Waiting w) ∧ Same s t) ∨
    (Post.P sv ∧ ∃ s1, Same s s1 ∧ Same (set s1 .hart_state (.HART_ACTIVE ())) t) := by
  have u := h0.user
  unfold run_hart_waiting at h
  obtain ⟨wake, s1, k, h⟩ := bind_ok (x := shouldWakeForInterrupt _) h
  have same := (same_of_K (keeps.LeanRV64D.Functions.shouldWakeForInterrupt h0 _)
    (Same.rfl' s) k).1
  have u1 : User s1 := (same.regs _ (by simp [fixedRegs])).trans u
  have noprint : get_config_print_instr () = false := by decide
  -- every exit that wakes the hart: write `hart_state`, then code that keeps everything
  have woke : ∀ (m : SailM Step), (∀ s0, Start s0 → K s0 m) →
      (writeReg .hart_state (.HART_ACTIVE ()) >>= fun _ => m) s1 = .ok sv t →
      Post.P sv ∧ ∃ s2, Same s s2 ∧ Same (set s2 .hart_state (.HART_ACTIVE ())) t := by
    intro m km hm
    obtain ⟨_, s2, w, hm⟩ := bind_ok (x := writeReg _ _) hm
    have e := writeReg_ok w
    subst e
    have u2 : User (set s1 .hart_state (.HART_ACTIVE ())) := (get_set_ne (by decide)).trans u1
    have h2 : Start (set s1 .hart_state (.HART_ACTIVE ())) := by
      refine h0.move u2 ?_ (get_set_ne (by decide) |>.trans (same.regs _ (by simp [fixedRegs])))
        (get_set_ne (by decide) |>.trans (same.regs _ (by simp [fixedRegs])))
        (get_set_ne (by decide) |>.trans (same.regs _ (by simp [fixedRegs])))
        (get_set_ne (by decide) |>.trans (same.regs _ (by simp [fixedRegs])))
      rw [get_set_ne (by decide)]; exact same.mstatus
    obtain ⟨a, b⟩ := same_of_K (km _ h2) (Same.rfl' _) hm
    exact ⟨b, s1, same, a⟩
  dsimp only at h
  simp only [noprint, Bool.false_eq_true, ite_false, pure_bind] at h
  split at h
  · exact Or.inr (woke _ (fun s0 _ => KM.pure (m := SailM) (by
      intro p e pc q; cases q)) h)
  · cases wr <;> cases ex <;> cases hv : valid_reservation () <;> rw [hv] at h <;> dsimp only at h
    all_goals first
      | (refine Or.inr (woke _ (fun s0 h0 => ?_) h); keeps; done)
      | (obtain ⟨rfl, rfl⟩ := pure_ok h; exact Or.inl ⟨⟨_, rfl⟩, same⟩)

/-- What the handler of a step's outcome may do, from a state still in User. -/
def Handled [Scope] (s t : St) : Prop := Rights s t ∧ MemOk s t ∧ (Stayed s t ∨
  (NextTrap s t ∧ t.regs.get? .hart_state = s.regs.get? .hart_state))

theorem Handled.same [Scope] {s t : St} (u : User s) (h : Same s t) : Handled s t :=
  ⟨.of_frame (.of_same h), h.mem, Or.inl (.of_same h u)⟩

theorem Handled.trap [Scope] {s t : St} (h : Frame s t ∧ NextTrap s t) : Handled s t :=
  ⟨.of_frame h.1, h.1.mem, Or.inr ⟨h.2, h.1.hart⟩⟩

/-- The handler of `try_step`, copied from the model: `try_step_eq` below checks the copy. -/
noncomputable def handler (sv : Step) : SailM Unit := do
  match sv with
  | .Step_Pending_Interrupt (intr, priv) =>
    (do
      let _ : Unit :=
        if ((get_config_print_instr ()) : Bool)
        then (print_bits "Handling interrupt: " (interruptType_bits_forwards intr))
        else ()
      (handle_interrupt intr priv))
  | .Step_Ext_Fetch_Failure e => (pure (ext_handle_fetch_check_error e))
  | .Step_Fetch_Failure (vaddr, e) => (handle_exception (bits_of_virtaddr vaddr) e)
  | .Step_Waiting _ =>
    sail_assert (hart_is_waiting (← readReg .hart_state)) "cannot be Waiting in a non-Wait state"
  | .Step_Execute (.Retire_Success (), _) =>
    sail_assert (hart_is_active (← readReg .hart_state)) "postlude/step.sail:219.74-219.75"
  | .Step_Execute (.ExecuteAs _, _) =>
    (internal_error "postlude/step.sail" 223
      "Multiple chained ExecuteAs (only one redirection is supported).")
  | .Step_Execute (.Trap (priv, exc, pc), _) =>
    (set_next_pc (← (exception_handler priv exc pc)))
  | .Step_Execute (.Illegal_Instruction (), instbits) =>
    (handle_exception (zero_extend (m := 64) instbits) (.E_Illegal_Instr ()))
  | .Step_Execute (.Virtual_Instruction (), instbits) =>
    (handle_exception (zero_extend (m := 64) instbits) (.E_Virtual_Instr ()))
  | .Step_Execute (.Enter_Wait wr, instbits) =>
    (do
      if ((wait_is_nop wr) : Bool)
      then
        sail_assert (hart_is_active (← readReg .hart_state)) "postlude/step.sail:232.41-232.42"
      else
        (do
          let _ ← (( do
            if ((get_config_print_instr ()) : Bool)
            then
              (pure (print_endline
                  (HAppend.hAppend "entering "
                    (HAppend.hAppend (wait_name_forwards wr)
                      (HAppend.hAppend " state at PC " (BitVec.toFormatted (← readReg .PC)))))))
            else (pure ()) ) : SailM Unit )
          writeReg .hart_state (.HART_WAITING (wr, instbits))))
  | .Step_Execute (.Ext_CSR_Check_Failure (), _) => (pure (ext_check_CSR_fail ()))
  | .Step_Execute (.Ext_ControlAddr_Check_Failure e, _) =>
    (pure (ext_handle_control_check_error e))
  | .Step_Execute (.Ext_DataAddr_Check_Failure e, _) => (pure (ext_handle_data_check_error e))
  | .Step_Execute (.Ext_XRET_Priv_Failure (), _) => (pure (ext_fail_xret_priv ()))

/-- An assertion on the hart's state changes nothing. -/
theorem hart_assert {f : HartState → Bool} {m : String} {s t : St} {u : Unit}
    (h : ((readReg .hart_state : SailM _) >>= fun a => sail_assert (f a) m) s = .ok u t) : t = s := by
  obtain ⟨_, _, h⟩ := rd_ok h
  exact (assert_ok h).2

theorem handler_spec [Scope] [HooksOk] {sv : Step} {s t : St} {r : Unit} (h0 : Start s)
    (good : Post.P sv) (h : handler sv s = .ok r t) : Handled s t := by
  have u := h0.user
  have nothing : ∀ {x : Unit} {w : St}, (pure x : SailM Unit) s = .ok r w → Handled s w := by
    intro x w h
    obtain ⟨_, rfl⟩ := pure_ok h
    exact .same u (.rfl' s)
  unfold handler at h
  cases sv with
  | Step_Pending_Interrupt a => exact .trap (handle_interrupt_spec u h)
  | Step_Ext_Fetch_Failure e => exact nothing h
  | Step_Fetch_Failure a => exact .trap (handle_exception_spec h0 h)
  | Step_Waiting w => rw [hart_assert h]; exact .same u (.rfl' s)
  | Step_Execute a =>
    obtain ⟨res, bits⟩ := a
    cases res with
    | Retire_Success a => rw [hart_assert h]; exact .same u (.rfl' s)
    | ExecuteAs a => exact absurd h error_not_ok
    | Trap a =>
      obtain ⟨p, e, pc⟩ := a
      cases (show p = .User from good p e pc rfl)
      obtain ⟨x, s1, k, h⟩ := bind_ok (x := exception_handler _ _ _) h
      obtain ⟨f, to⟩ := exception_spec h0 k
      exact .trap (then_next f to h)
    | Illegal_Instruction a => exact .trap (handle_exception_spec h0 h)
    | Virtual_Instruction a => exact .trap (handle_exception_spec h0 h)
    | Enter_Wait wr =>
      try dsimp only at h
      split at h
      · rw [hart_assert h]; exact .same u (.rfl' s)
      · have noprint : get_config_print_instr () = false := by decide
        simp only [noprint, Bool.false_eq_true, ite_false, pure_bind] at h
        have e := writeReg_ok h
        subst e
        refine ⟨⟨fun q hq => get_set_ne (fun e => ?_), by rw [get_set_ne (by decide)]⟩, .write s .hart_state _ (fun _ => by decide),
          Or.inl ⟨(get_set_ne (by decide)).trans u, by rw [get_set_ne (by decide)],
            get_set_ne (by decide), get_set_ne (by decide)⟩⟩
        subst e; simp [rightsRegs] at hq
    | Ext_CSR_Check_Failure a => exact nothing h
    | Ext_ControlAddr_Check_Failure a => exact nothing h
    | Ext_DataAddr_Check_Failure a => exact nothing h
    | Ext_XRET_Priv_Failure a => exact nothing h

/-- The rest of `try_step` after the handler, copied from the model. -/
noncomputable def tail (step_val : Step) : SailM Bool := do
  match (← readReg .hart_state) with
  | .HART_WAITING _ => (pure true)
  | .HART_ACTIVE () =>
    (do
      (tick_pc ())
      let retired : Bool :=
        match step_val with
        | .Step_Execute (.Retire_Success (), g__0) => true
        | .Step_Execute (.Enter_Wait wr, g__1) =>
          (if ((wait_is_nop wr) : Bool)
          then true
          else false)
        | _ => false
      let _ ← (( do
        if ((←((pure retired) <&&> (do
             readReg .minstret_increment))) : Bool)
        then writeReg .minstret (BitVec.addInt (← readReg .minstret) 1)
        else (pure ()) ) : SailM Unit )
      let _ ← (( do
        if ((get_config_rvfi ()) : Bool)
        then
          writeReg .rvfi_pc_data (Sail.BitVec.updateSubrange (← readReg .rvfi_pc_data) 127 64
            (zero_extend (m := 64) (← (get_arch_pc ()))))
        else (pure ()) ) : SailM Unit )
      let _ : Unit := (ext_post_step_hook ())
      let _ : Unit :=
        if (retired : Bool)
        then (instret_callback ())
        else ()
      (pure false))

/-- The first part: what happened in this step. -/
noncomputable def first (n : Nat) (w : Bool) : SailM Step := do
  match (← readReg .hart_state) with
  | .HART_WAITING (wr, bits) => (run_hart_waiting n wr bits w)
  | .HART_ACTIVE () => (run_hart_active n)

theorem try_step_eq (n : Nat) (w : Bool) : try_step n w = (do
    writeReg .minstret_increment (← should_inc_minstret (← readReg .cur_privilege))
    let sv ← (first n w : SailM Step)
    let _ ← (handler sv : SailM Unit)
    tail sv) := by
  unfold try_step first handler tail
  rfl

theorem and_read {a c : Bool} {s t : St}
    (h : ((pure a : SailM Bool) <&&> (readReg .minstret_increment : SailM Bool)) s = .ok c t) :
    t = s := by
  cases a
  · have e : ((pure false : SailM Bool) <&&> readReg .minstret_increment) = pure false := by
      simp [andM, ToBool.toBool]
    rw [e] at h
    exact (pure_ok h).2.symm
  · have e : ((pure true : SailM Bool) <&&> readReg .minstret_increment)
        = readReg .minstret_increment := by
      simp [andM, ToBool.toBool]
    rw [e] at h
    exact (readReg_ok h).1

/-- What the tail changes: the program counter takes `nextPC`; counters and rvfi. -/
theorem tail_spec {sv : Step} {s t : St} {b : Bool} (h : tail sv s = .ok b t) :
    t.mem = s.mem ∧ Present s t ∧ ((t = s ∧ ∃ x, s.regs.get? .hart_state = some (.HART_WAITING x)) ∨
    (s.regs.get? .hart_state = some (.HART_ACTIVE ()) ∧
      t.regs.get? .PC = s.regs.get? .nextPC ∧
      ∀ q, q ≠ .PC → q ≠ .minstret → q ≠ .rvfi_pc_data → t.regs.get? q = s.regs.get? q)) := by
  unfold tail at h
  obtain ⟨hs, hh, h⟩ := rd_ok h
  cases hs with
  | HART_WAITING x =>
    obtain ⟨_, rfl⟩ := pure_ok h
    exact ⟨rfl, fun _ h => h, Or.inl ⟨rfl, _, hh⟩⟩
  | HART_ACTIVE u =>
    suffices t.mem = s.mem ∧ Present s t ∧ t.regs.get? .PC = s.regs.get? .nextPC ∧ ∀ q, q ≠ .PC →
        q ≠ .minstret → q ≠ .rvfi_pc_data → t.regs.get? q = s.regs.get? q from
      ⟨this.1, this.2.1, Or.inr ⟨hh, this.2.2⟩⟩
    unfold tick_pc at h
    simp only [bind_assoc] at h
    obtain ⟨x, hx, h⟩ := rd_ok h
    obtain ⟨_, s1, k, h⟩ := bind_ok (x := writeReg .PC x) h
    have e := writeReg_ok k
    subst e
    obtain ⟨y, hy, h⟩ := rd_ok h
    have norvfi : get_config_rvfi () = false := by decide
    simp only [pure_bind, norvfi, Bool.false_eq_true, ite_false] at h
    have pc : ∀ t' : St, t'.mem = s.mem →
        (∀ q, q ≠ .minstret → t'.regs.get? q = (set s .PC x).regs.get? q) →
        Present (set s .PC x) t' →
        t'.mem = s.mem ∧ Present s t' ∧ t'.regs.get? .PC = s.regs.get? .nextPC ∧
        ∀ q, q ≠ .PC → q ≠ .minstret → q ≠ .rvfi_pc_data → t'.regs.get? q = s.regs.get? q := by
      intro t' mem same has
      refine ⟨mem, fun q h => has q (Present.insert s .PC x q h), by rw [same _ (by decide), get_set_eq, hx], fun q h1 h2 _ => ?_⟩
      rw [same _ h2, get_set_ne h1.symm]
    obtain ⟨c, s2, k, h⟩ := bind_ok h
    have e : s2 = set s .PC x := and_read k
    subst e
    cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true, bind_assoc, pure_bind] at h
    case false =>
      obtain ⟨_, rfl⟩ := pure_ok h
      exact pc _ rfl (fun _ _ => rfl) (fun _ h => h)
    case true =>
      obtain ⟨m, _, h⟩ := rd_ok h
      obtain ⟨_, s4, k, h⟩ := bind_ok (x := writeReg .minstret _) h
      have e := writeReg_ok k
      subst e
      obtain ⟨_, rfl⟩ := pure_ok h
      exact pc _ rfl (fun q hq => get_set_ne hq.symm) (Present.insert _ _ _)

theorem first_spec [Scope] [HooksOk] {n : Nat} {w : Bool} {s t : St} {sv : Step} (h0 : Start s)
    (h : first n w s = .ok sv t) :
    User t ∧ Rights s t ∧ MemOk s t ∧ Stayed s t ∧ Post.P sv ∧
      ((∃ x, sv = .Step_Waiting x) ∨ t.regs.get? .hart_state = some (.HART_ACTIVE ())) := by
  have u := h0.user
  unfold first at h
  obtain ⟨hs, hh, h⟩ := rd_ok h
  cases hs with
  | HART_WAITING a =>
    obtain ⟨wr, bits⟩ := a
    rcases waiting_spec h0 h with ⟨x, same⟩ | ⟨good, s1, a, b⟩
    · exact ⟨(same.regs _ (by simp [fixedRegs])).trans u, .of_frame (.of_same same), same.mem,
        .of_same same u, by obtain ⟨_, rfl⟩ := x; trivial, Or.inl x⟩
    · have u1 : User (set s1 .hart_state (.HART_ACTIVE ())) :=
        (get_set_ne (by decide)).trans ((a.regs _ (by simp [fixedRegs])).trans u)
      have keep : ∀ q ∈ fixedRegs, q ≠ .hart_state → t.regs.get? q = s.regs.get? q := by
        intro q hq ne
        rw [b.regs q hq, get_set_ne ne.symm, a.regs q hq]
      have ms : (t.regs.get? .mstatus).map (· &&& execMask)
          = (s.regs.get? .mstatus).map (· &&& execMask) := by
        rw [b.mstatus, get_set_ne (by decide), a.mstatus]
      have ut : User t := (keep _ (by simp [fixedRegs]) (by decide)).trans u
      have mem : MemOk s t := a.mem.trans ((MemOk.write s1 .hart_state _ (fun _ => by decide)).trans b.mem)
      refine ⟨ut, ⟨fun q hq => keep q ?_ ?_, ?_⟩, mem,
        ⟨ut, ms, keep _ (by simp [fixedRegs]) (by decide),
          keep _ (by simp [fixedRegs]) (by decide)⟩, good, Or.inr ?_⟩
      · revert hq; simp [rightsRegs, fixedRegs]; grind
      · rintro rfl; simp [rightsRegs] at hq
      · have := congrArg (Option.map (· &&& trapMask)) ms
        simpa [Option.map_map, Function.comp_def, trap_and] using this
      · exact (b.regs _ (by simp [fixedRegs])).trans (get_set_eq _ _ _)
  | HART_ACTIVE a =>
    have k := same_of_K (keeps.LeanRV64D.Functions.run_hart_active h0 n) (Same.rfl' s) h
    obtain ⟨same, good⟩ := k
    exact ⟨(same.regs _ (by simp [fixedRegs])).trans u, .of_frame (.of_same same), same.mem,
      .of_same same u, good, Or.inr ((same.regs _ (by simp [fixedRegs])).trans hh)⟩

/-- Everything about one step begun in User mode. -/
theorem step_spec [Scope] [HooksOk] (n : Nat) (w b : Bool) (s t : St) (h0 : Start s)
    (h : try_step n w s = .ok b t) :
    Rights s t ∧ MemOk s t ∧ (Stayed s t ∨ AtM s t (t.regs.get? .PC) ∨ AtS s t (t.regs.get? .PC)) := by
  have u := h0.user
  rw [try_step_eq] at h
  obtain ⟨p, hp, h⟩ := rd_ok h
  cases u.symm.trans hp
  obtain ⟨inc, s1, k, h⟩ := bind_ok (x := should_inc_minstret _) h
  have same := (same_of_K (keeps.LeanRV64D.Functions.should_inc_minstret h0 _)
    (Same.rfl' s) k).1
  obtain ⟨s2, f2, _, o2, h⟩ := wr_ok h (by decide) (by decide) (by decide)
  have f02 : Frame s s2 := (Frame.of_same same).trans f2
  have u2 : User s2 := by
    unfold User
    rw [o2 _ (by decide)]; exact (same.regs _ (by simp [fixedRegs])).trans u
  have ms2 : Stayed s s2 := ⟨u2, by rw [o2 _ (by decide)]; exact same.mstatus,
    by rw [o2 _ (by decide)]; exact same.regs _ (by simp [fixedRegs]),
    by rw [o2 _ (by decide)]; exact same.regs _ (by simp [fixedRegs])⟩
  obtain ⟨sv, s3, k1, h⟩ := bind_ok (x := first n w) h
  have h2 : Start s2 := h0.move u2 ms2.2.1 (f02.regs _ (by simp [rightsRegs]))
    (f02.regs _ (by simp [rightsRegs])) (f02.regs _ (by simp [rightsRegs]))
    (f02.regs _ (by simp [rightsRegs]))
  obtain ⟨u3, r3, m3, st3, good, hart⟩ := first_spec h2 k1
  have h3 : Start s3 := h2.move u3 st3.2.1 (r3.regs _ (by simp [rightsRegs]))
    (r3.regs _ (by simp [rightsRegs])) (r3.regs _ (by simp [rightsRegs]))
    (r3.regs _ (by simp [rightsRegs]))
  obtain ⟨_, s4, k2, h⟩ := bind_ok (x := handler sv) h
  obtain ⟨r4, m4, out⟩ := handler_spec h3 good k2
  have tailmem := (tail_spec h).1
  have m5 : MemOk s4 t := by
    refine ⟨fun a _ => by rw [tailmem], fun _ q hq => ?_, (tail_spec h).2.1,
      fun a h' => by rw [tailmem]; exact h'⟩
    rcases (tail_spec h).2.2 with ⟨rfl, _⟩ | ⟨_, _, k⟩
    · rfl
    · refine k q ?_ ?_ ?_
      all_goals rintro rfl; simp [devRegs] at hq
  have m04 : MemOk s t := f02.mem.trans (m3.trans (m4.trans m5))
  have r04 : Rights s s4 := (Rights.of_frame f02).trans (r3.trans r4)
  -- the trap vector registers at the trap are those at the start
  have tm : s3.regs.get? .mtvec = s.regs.get? .mtvec :=
    ((Rights.of_frame f02).trans r3).regs _ (by simp [rightsRegs])
  have ts : s3.regs.get? .stvec = s.regs.get? .stvec :=
    ((Rights.of_frame f02).trans r3).regs _ (by simp [rightsRegs])
  -- the tail writes only the program counter, a counter and rvfi
  have keep : ∀ q, q ≠ .PC → q ≠ .minstret → q ≠ .rvfi_pc_data →
      t.regs.get? q = s4.regs.get? q := by
    rcases (tail_spec h).2.2 with ⟨rfl, _⟩ | ⟨_, _, k⟩
    · exact fun _ _ _ _ => rfl
    · exact k
  have rt : Rights s t := by
    refine r04.trans ⟨fun q hq => keep q ?_ ?_ ?_, by rw [keep _ (by decide) (by decide) (by decide)]⟩
    all_goals rintro rfl; simp [rightsRegs] at hq
  refine ⟨rt, m04, ?_⟩
  rcases out with stay | ⟨trap, hart4⟩
  · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
    all_goals rw [keep _ (by decide) (by decide) (by decide)]
    · exact stay.1
    · rw [stay.2.1, st3.2.1, ms2.2.1]
    · rw [stay.2.2.1, st3.2.2.1, ms2.2.2.1]
    · rw [stay.2.2.2, st3.2.2.2, ms2.2.2.2]
  · -- a trap: the step was not a wait, so the hart is active and `nextPC` reaches `PC`
    have active : s4.regs.get? .hart_state = some (.HART_ACTIVE ()) := by
      rcases hart with ⟨x, rfl⟩ | a
      · have e := hart_assert k2
        subst e
        rcases trap with ⟨p, _⟩ | ⟨p, _⟩ <;> cases u3.symm.trans p
      · rw [hart4]; exact a
    have pc : t.regs.get? .PC = s4.regs.get? .nextPC := by
      rcases (tail_spec h).2.2 with ⟨_, x, hx⟩ | ⟨_, k, _⟩
      · cases active.symm.trans hx
      · exact k
    refine Or.inr ?_
    rcases trap with ⟨p, v, c, x, a, q, d, e⟩ | ⟨p, v, c, x, a, q, d, e⟩
    · refine Or.inl ⟨?_, v, c, x, tm.symm.trans a, ?_, d, pc.trans e⟩
      · rw [keep _ (by decide) (by decide) (by decide)]; exact p
      · rw [keep _ (by decide) (by decide) (by decide)]; exact q
    · refine Or.inr ⟨?_, v, c, x, ts.symm.trans a, ?_, d, pc.trans e⟩
      · rw [keep _ (by decide) (by decide) (by decide)]; exact p
      · rw [keep _ (by decide) (by decide) (by decide)]; exact q

/- STATEMENT 1 -/

/-- After one step begun in User mode the machine is still in User mode, or it has trapped: the
program counter is the one the trap vector register gives for the cause, and that register is as it
was before the step.

The hypothesis `h` leaves out the steps that end in an error of the model (`Sail.Error`):
`User` (the model's own exception: `internal_error`, something it does not implement), `Assertion`
(a `sail_assert` that fails), `Unreachable` (a register is read that the state does not hold),
`OutOfMemoryRange` (a byte is read that `mem` does not hold) and `Exit`. Nothing is claimed about
those. `Restricted/Instr.lean` runs one instruction of each group to an `.ok` end. -/
theorem user_step [QuietHooks] (n : Nat) (w b : Bool) (s s' : St)
    (hu : s.regs.get? .cur_privilege = some .User) (h : try_step n w s = .ok b s') :
    s'.regs.get? .cur_privilege = some .User ∨
    (s'.regs.get? .cur_privilege = some .Machine ∧
      s'.regs.get? .mtvec = s.regs.get? .mtvec ∧
      ∃ tvec cause pc, s.regs.get? .mtvec = some tvec ∧ s'.regs.get? .mcause = some cause ∧
        tvec_addr tvec cause = some pc ∧ s'.regs.get? .PC = some pc) ∨
    (s'.regs.get? .cur_privilege = some .Supervisor ∧
      s'.regs.get? .stvec = s.regs.get? .stvec ∧
      ∃ tvec cause pc, s.regs.get? .stvec = some tvec ∧ s'.regs.get? .scause = some cause ∧
        tvec_addr tvec cause = some pc ∧ s'.regs.get? .PC = some pc) := by
  obtain ⟨r, _, out⟩ := @step_spec Scope.all HooksOk.all n w b s s' (Start.all hu) h
  rcases out with stay | ⟨p, rest⟩ | ⟨p, rest⟩
  · exact Or.inl stay.1
  · exact Or.inr (Or.inl ⟨p, r.regs _ (by simp [rightsRegs]), rest⟩)
  · exact Or.inr (Or.inr ⟨p, r.regs _ (by simp [rightsRegs]), rest⟩)

/- STATEMENT 2 -/

/-- One step begun in User mode changes no register that holds rights, trap or not (`rightsRegs`:
mtvec, stvec, medeleg, mideleg, satp, pmpcfg, pmpaddr, misa, mie, mcounteren, scounteren, menvcfg,
senvcfg, mseccfg, mscratch, sscratch, mstateen, sstateen). If the machine is still in User mode it
has also kept mepc and sepc, and all of mstatus but FS, VS, SD. After a trap mstatus may differ
in FS, VS, SD and in what the trap itself writes: SIE, MIE, SPIE, MPIE, SPP, MPP, SPELP, MPELP. -/
theorem user_step_rights [QuietHooks] (n : Nat) (w b : Bool) (s s' : St)
    (hu : s.regs.get? .cur_privilege = some .User) (h : try_step n w s = .ok b s') :
    (∀ r ∈ rightsRegs, s'.regs.get? r = s.regs.get? r) ∧
    (s'.regs.get? .mstatus).map (· &&& trapMask) = (s.regs.get? .mstatus).map (· &&& trapMask) ∧
    (s'.regs.get? .cur_privilege = some .User →
      (s'.regs.get? .mstatus).map (· &&& execMask) = (s.regs.get? .mstatus).map (· &&& execMask) ∧
      s'.regs.get? .mepc = s.regs.get? .mepc ∧ s'.regs.get? .sepc = s.regs.get? .sepc) := by
  obtain ⟨r, _, out⟩ := @step_spec Scope.all HooksOk.all n w b s s' (Start.all hu) h
  refine ⟨r.regs, r.mstatus, fun u => ?_⟩
  rcases out with stay | ⟨p, _⟩ | ⟨p, _⟩
  · exact stay.2
  · cases u.symm.trans p
  · cases u.symm.trans p

/- The masks, field by field, with the model's own names. -/

theorem field {a b m : BitVec 64} (h : a &&& m = b &&& m) (hi lo : Nat)
    (hm : Sail.BitVec.extractLsb m hi lo = BitVec.allOnes _) :
    Sail.BitVec.extractLsb a hi lo = Sail.BitVec.extractLsb b hi lo := by
  have := congrArg (fun x => Sail.BitVec.extractLsb x hi lo) h
  simpa only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb'_and,
    show BitVec.extractLsb' lo (hi - lo + 1) m = BitVec.allOnes _ from hm,
    BitVec.and_allOnes] using this

/-- Fields no step from User mode changes, not even by trapping. -/
theorem fields_always {a b : BitVec 64} (h : a &&& trapMask = b &&& trapMask) :
    _get_Mstatus_MPRV a = _get_Mstatus_MPRV b ∧ _get_Mstatus_SUM a = _get_Mstatus_SUM b ∧
    _get_Mstatus_MXR a = _get_Mstatus_MXR b ∧ _get_Mstatus_TVM a = _get_Mstatus_TVM b ∧
    _get_Mstatus_TW a = _get_Mstatus_TW b ∧ _get_Mstatus_TSR a = _get_Mstatus_TSR b ∧
    _get_Mstatus_XS a = _get_Mstatus_XS b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact field h 17 17 (by decide)
  · exact field h 18 18 (by decide)
  · exact field h 19 19 (by decide)
  · exact field h 20 20 (by decide)
  · exact field h 21 21 (by decide)
  · exact field h 22 22 (by decide)
  · exact field h 16 15 (by decide)

/-- Fields a step that stays in User mode does not change either. -/
theorem fields_no_trap {a b : BitVec 64} (h : a &&& execMask = b &&& execMask) :
    _get_Mstatus_SIE a = _get_Mstatus_SIE b ∧ _get_Mstatus_MIE a = _get_Mstatus_MIE b ∧
    _get_Mstatus_SPIE a = _get_Mstatus_SPIE b ∧ _get_Mstatus_MPIE a = _get_Mstatus_MPIE b ∧
    _get_Mstatus_SPP a = _get_Mstatus_SPP b ∧ _get_Mstatus_MPP a = _get_Mstatus_MPP b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact field h 1 1 (by decide)
  · exact field h 3 3 (by decide)
  · exact field h 5 5 (by decide)
  · exact field h 7 7 (by decide)
  · exact field h 8 8 (by decide)
  · exact field h 12 11 (by decide)

end Restricted
