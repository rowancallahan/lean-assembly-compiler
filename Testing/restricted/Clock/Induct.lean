/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- THE SIMULATION over whole executions, with the log: an execution of the machine with a moving
clock is one of today's machine with the same log, ending in a state that is alike. -/
import Clock.Window
import Clock.User
import Link.LearnsReal
import Link.Known
import Link.Proved
import Restricted.KernelSafe
import Restricted.AlikeKernel
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace ClockReal
open Box Restricted Restricted.Kernel ClockSteps
open Proven (xval xset)

/-- box.S is between the read of the clock into t1 and t1's reload -/
def InWindow (m : St) : Prop := m.regs.get? .cur_privilege = some .Machine ∧
  ∃ k, 41 ≤ k ∧ k ≤ 51 ∧ m.regs.get? .PC = some (BitVec.ofNat 64 (boxAt + 4 * k))

/-- today's state `m` and the real state `y`: alike but for the clocks, and t1 in the window -/
def Alike (m y : St) : Prop := Agree loose m y ∨
  (InWindow m ∧ Agree (.x6 :: loose) m y ∧
    (m.regs.get? .PC = some (BitVec.ofNat 64 (boxAt + 4 * 43)) → xval m.regs 5 = 0x2004000#64))

/-- the registers that today's machine has at every state -/
def needed : List Register := .mtimecmp :: Proven.xregs ++ [.PC, .nextPC, .minstret]

structure Inv (y m : Mc) : Prop where
  alike : Alike m.s y.s
  disk : y.disk = m.disk
  out : y.out = m.out
  round : y.round = m.round
  has : ∀ r ∈ needed, m.s.regs.contains r = true
  counts : m.s.regs.contains .minstret_increment = true ∨
    (m.s.regs.get? .cur_privilege = some .Machine ∧ pc m.s = some image.start)

theorem priv_loose : Register.cur_privilege ∉ loose ∧ Register.cur_privilege ≠ .x6 := by
  decide +kernel
theorem pc_loose : Register.PC ∉ loose ∧ Register.PC ≠ .x6 := by decide +kernel

theorem Alike.get {m y : St} (a : Alike m y) (r : Register) (h : r ∉ loose) (h6 : r ≠ .x6) :
    y.regs.get? r = m.regs.get? r := by
  rcases a with a | ⟨_, a, _⟩
  · exact a.get r h
  · exact a.get r (fun c => (List.mem_cons.1 c).elim h6 h)

theorem Alike.at_ {m y : St} (a : Alike m y) (d : BitVec 64) : atM y d ↔ atM m d := by
  unfold atM Restricted.Kernel.pc
  rw [a.get .PC pc_loose.1 pc_loose.2, a.get .cur_privilege priv_loose.1 priv_loose.2]

theorem Alike.rel {y m : Mc} (i : Inv y m) : Rel image y m := by
  have common : ∀ {E}, Agree E m.s y.s → y.s.mem = m.s.mem ∧
      (y.s.cycleCount = m.s.cycleCount ∧ y.s.sailOutput = m.s.sailOutput) ∧
      ∀ r, m.s.regs.contains r = true → y.s.regs.contains r = true :=
    fun a => ⟨a.mem, a.rest, a.regs.there⟩
  have c : y.s.mem = m.s.mem ∧
      (y.s.cycleCount = m.s.cycleCount ∧ y.s.sailOutput = m.s.sailOutput) ∧
      ∀ r, m.s.regs.contains r = true → y.s.regs.contains r = true := by
    rcases i.alike with a | ⟨_, a, _⟩ <;> exact common a
  refine ⟨i.disk, i.out, i.round, c.1, c.2.1, fun r h h6 => i.alike.get r h h6, ?_, c.2.2⟩
  rcases i.alike with a | ⟨⟨priv, k, lo, hi, at_⟩, _, _⟩
  · exact .inl (a.get .x6 (by decide +kernel))
  · refine .inr ⟨priv, k, lo, hi, ?_⟩
    unfold Restricted.Kernel.pc
    rw [at_, show image.decideEnd = BitVec.ofNat 64 boxAt by decide +kernel, ← BitVec.ofNat_add]

theorem contains_of_get {m : Proven.Regs} {r : Register} {v : RegisterType r}
    (h : m.get? r = some v) : m.contains r = true := by
  rw [Std.ExtDHashMap.contains_eq_isSome_get?, h]; rfl

theorem present_contains {s t : St} (p : Restricted.Present s t) (r : Register)
    (h : s.regs.contains r = true) : t.regs.contains r = true := by
  rw [Std.ExtDHashMap.contains_eq_isSome_get?] at h ⊢
  exact Option.isSome_iff_ne_none.2 (p r (Option.isSome_iff_ne_none.1 h))

/-- a step of our code from the word's `Ready`: nothing gets lost, and the step counts -/
theorem mono {E E' s t pc_ w i m} (hpc : s.regs.get? .PC = some pc_) (mach : Mach s m)
    (code : Code s pc_ w) (dec : ∀ u, Mach u m → ext_decode w u = .ok i u)
    (plain : is_lpad_instruction i = false)
    (r : ClockSteps.Ready E (next s pc_) m i E') (sub : E ⊆ ClockSteps.loose) (step : StepTo s t) :
    (∀ q, s.regs.contains q = true → t.regs.contains q = true) ∧
      t.regs.contains .minstret_increment = true := by
  have mn := Restricted.Kernel.mach_next mach pc_
  obtain ⟨⟨u, u', e, -, -, kept, there, -⟩, -⟩ := ready_both r (agree_refl _ _) sub mn
  have npc : (next s pc_).regs.contains .nextPC = true := by
    unfold next; simp
  have inc : (next s pc_).regs.contains .minstret_increment = true := by
    unfold next; simp [Std.ExtDHashMap.contains_insert]
  have more : ∀ q, s.regs.contains q = true → (next s pc_).regs.contains q = true := fun q h => by
    unfold next; simp [Std.ExtDHashMap.contains_insert, h]
  obtain ⟨c, hc⟩ := mach.minstret
  obtain ⟨n, hn⟩ : ∃ n, u.regs.get? .nextPC = some n := by
    have := there _ npc
    rw [Std.ExtDHashMap.contains_eq_isSome_get?] at this
    exact Option.isSome_iff_exists.1 this
  have st := step_way mach code hpc dec plain e ((kept _ (by simp)).trans mn.hart) hn
    (r := c) ((kept _ (by simp)).trans (by
      unfold next; simp [Std.ExtDHashMap.get?_insert, hc]))
    ((kept _ (by simp)).trans (by unfold next; simp [Std.ExtDHashMap.get?_insert]))
  have eq := det mach step ⟨0, false, _, st⟩
  subst eq
  refine ⟨fun q h => ?_, ?_⟩
  · simp [Std.ExtDHashMap.contains_insert, there q (more q h)]
  · simp [Std.ExtDHashMap.contains_insert, there _ inc]

section
variable [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
  {v : Driver} (good : v.Good) {u : Setup} {program : List UInt8} {m0 : Mc}
  (fit : Fits image u) (boot : BootFor MisaOk image u program m0)
include good fit boot

theorem priv_of_reach {m : Mc} (r : Reach image v u.blocks m0 m) :
    m.s.regs.get? .cur_privilege = some .Machine ∨ m.s.regs.get? .cur_privilege = some .User := by
  cases (way_for_ever v good u program m0 m fit Link.nanoDoes boot r).1 with
  | step _ _ here _ => exact .inl here.priv
  | here _ p =>
    rcases p with (top | user) | spin
    · obtain ⟨_, h⟩ := top.own.mach; exact .inl h.priv
    · obtain ⟨_, _, _, run, _⟩ := user.way
      exact .inr run.user
    · obtain ⟨z, xs, mem, h, _⟩ := spin.at_
      obtain ⟨_, q⟩ := h.own.mach; exact .inl q.priv

/-- the disk is asked only as it may be: else today's disk step could jump into `panic` -/
theorem asked_of_reach {m : Mc} (r : Reach image v u.blocks m0 m) (at_ : atM m.s image.blkIo) :
    Asked u.blocks m := by
  apply Classical.byContradiction
  intro no
  let bad : Mc := { m with s := { m.s with regs := m.s.regs.insert .PC image.panic } }
  have step : Step image v u.blocks m bad := .io m bad at_ (fun a => absurd a no)
  refine (Restricted.Kernel.good_for_ever v good u program m0 bad fit Link.nanoDoes boot
    (.more _ _ r step)).2.1 ⟨?_, ?_⟩
  · show (m.s.regs.insert .PC image.panic).get? .PC = some image.panic
    simp
  · show (m.s.regs.insert .PC image.panic).get? .cur_privilege = some .Machine
    rw [get_put _ _ _ _ (by decide)]; exact at_.2

/-- a driver's call -/
theorem driver_step {m y y' : Mc} (r : Reach image v u.blocks m0 m) (i : Inv y m)
    (d : BitVec 64) (hd : d ∈ [image.blkInit, image.blkIo, image.putn]) (at_ : atM m.s d)
    (st : StepReal image v u.blocks y y') :
    ∃ m', Step image v u.blocks m m' ∧ Inv y' m' := by
  have out : d ∉ [image.start] ∧ ¬ InBoxText d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel
  have agree : Agree loose m.s y.s := by
    rcases i.alike with a | ⟨⟨-, k, lo, hi, p⟩, -, -⟩
    · exact a
    refine absurd ?_ out.2
    have e : d = BitVec.ofNat 64 (boxAt + 4 * k) := Option.some.inj (at_.1.symm.trans p)
    unfold InBoxText boxAt at *
    rw [e, BitVec.toNat_ofNat]
    omega
  have rel := Alike.rel i
  have t1 : y.s.regs.get? .x6 = m.s.regs.get? .x6 := agree.get .x6 (by decide +kernel)
  have kept : ∀ q ∈ moved, m.s.regs.contains q = true := by
    have inc : m.s.regs.contains .minstret_increment = true := by
      rcases i.counts with c | ⟨-, c⟩
      · exact c
      exact absurd (List.mem_singleton.2 (Option.some.inj (at_.1.symm.trans c))) out.1
    intro q hq
    simp only [moved, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | rfl | rfl | rfl | rfl
    · exact i.has q (by simp [needed, h])
    · exact i.has _ (by simp [needed])
    · exact i.has _ (by simp [needed])
    · exact i.has _ (by simp [needed])
    · exact inc
  have done : ∀ (x' : Mc), Rel image x' (next_ m x') →
      x'.s.regs.get? .x6 = (next_ m x').s.regs.get? .x6 → Inv x' (next_ m x') := by
    intro x' q e
    have keep : ∀ r, m.s.regs.contains r = true → (next_ m x').s.regs.contains r = true :=
      fun r h => by
        show (after m.s x'.s).regs.contains r = true
        rw [contains_after, h, Bool.or_true]
    refine ⟨.inl ⟨⟨fun r h => ?_, q.there⟩, q.mem, q.rest⟩, q.disk, q.out, q.round,
      fun r h => keep r (i.has r h), .inl (keep _ (kept _ (by simp [moved])))⟩
    by_cases h6 : r = .x6
    · subst h6; exact e
    · exact q.regs r h h6
  have not_driver : ∀ e ∈ [image.blkInit, image.blkIo, image.putn], atM y.s e → e = d :=
    fun e _ a => Option.some.inj (((i.alike.at_ e).1 a).1.symm.trans at_.1)
  cases st with
  | cpu a b c s' h nd round counts keeps =>
    exact absurd ((i.alike.at_ d).2 at_) (nd d hd)
  | init _ a h =>
    have g := init_follows rel kept t1 h
    exact ⟨_, .init _ _ ((i.alike.at_ _).1 a) g.1, done _ g.2.1 g.2.2⟩
  | io _ a h =>
    have asked : Asked u.blocks y := by
      have q := asked_of_reach good fit boot r ((i.alike.at_ _).1 a)
      have x : ∀ j : Fin 32, j ≠ 6 → reg y.s j = reg m.s j := fun j h =>
        agree.x loose_sub j (.inl h)
      unfold Asked at q ⊢
      rw [x 10 (by decide), x 11 (by decide)]
      exact q
    have g := io_follows rel kept t1 h asked
    exact ⟨_, .io _ _ ((i.alike.at_ _).1 a) g.1, done _ g.2.1 g.2.2⟩
  | put _ a h =>
    have g := put_follows rel kept t1 h
    exact ⟨_, .put _ _ ((i.alike.at_ _).1 a) g.1, done _ g.2.1 g.2.2⟩

/-- an instruction of ours -/
theorem ours_step {m : Mc} {y y' : St} {a b c} (r : Reach image v u.blocks m0 m)
    (priv : m.s.regs.get? .cur_privilege = some .Machine) (alike : Alike m.s y)
    (nd : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM m.s d)
    (real : StepTo (ticked y a b c) y') :
    ∃ t, StepTo m.s t ∧ Alike t y' ∧ (∀ q, m.s.regs.contains q = true → t.regs.contains q = true) ∧
      t.regs.contains .minstret_increment = true := by
  have here := here_of_reach v good u program m0 m fit Link.nanoDoes boot r priv
  obtain ⟨-, at_, hpc, -, -, known, box⟩ := here
  have noX6 : Register.x6 ∉ loose := by decide +kernel
  have four : ∀ {E : List Register}, E ⊆ ClockSteps.loose → .x6 ∉ E → E ⊆ loose :=
    fun sub no x h => by
      have : ∀ x ∈ ClockSteps.loose, x ≠ .x6 → x ∈ loose := by decide +kernel
      exact this x (sub h) (fun e => no (e ▸ h))
  have five : ClockSteps.loose ⊆ .x6 :: loose := by
    intro x h; revert h x; decide +kernel
  have self : loose ⊆ loose := fun _ h => h
  by_cases inbox : InBoxText at_
  · obtain ⟨t, d⟩ := box inbox
    obtain ⟨k, k136, pck, ⟨E', kn, sub, x40⟩, -, ahead⟩ := box_step d
    have grow : (∀ q, m.s.regs.contains q = true → t.regs.contains q = true) ∧
        t.regs.contains .minstret_increment = true := by
      obtain ⟨_, _, _, mm, -, p, mach, code, dec, plain, fine, -⟩ := d.why
      obtain ⟨_, ready⟩ := fine loose loose_sub_ noX6
      exact mono p mach code dec plain ready loose_sub_ d.step
    refine ⟨t, d.step, ?_, grow⟩
    have at41 : ∀ j, j = k + 1 → 41 ≤ j → j ≤ 51 → k ≠ 77 → k ≠ 135 → InWindow t := by
      intro j e lo hi n1 n2
      have p := ahead n1 n2
      exact ⟨p.2, j, lo, hi, e ▸ p.1⟩
    rcases alike with ag | ⟨⟨-, j, lo, hi, pj⟩, ag, x5⟩
    · obtain ⟨s', one, after, sub'⟩ := cpu_machine kn loose_sub_ self ag real
      have mach : ∃ mm, Mach m.s mm := by
        obtain ⟨_, _, _, mm, -, -, q, -⟩ := d.why
        exact ⟨mm, q⟩
      obtain ⟨mm, mach⟩ := mach
      have same := det mach d.step one
      subst same
      by_cases t1 : Register.x6 ∈ E'
      · have e := x40 t1
        have p := ahead (by omega) (by omega)
        refine .inr ⟨at41 41 (by omega) (by omega) (by omega) (by omega) (by omega),
          after.more (fun _ h => five (sub' h)), fun q => ?_⟩
        rw [p.1, e] at q
        exact absurd (Option.some.inj q) (by decide +kernel)
      · exact .inl (after.more (four sub' t1))
    · have jk : j = k := by
        have q := congrArg BitVec.toNat (Option.some.inj (pj.symm.trans pck))
        unfold boxAt at q
        simp only [BitVec.toNat_ofNat] at q
        omega
      subst jk
      have t0 : j = 43 → xval m.s.regs 5 = 0x2004000#64 := fun e => x5 (e ▸ pj)
      have ap : apart j = .x6 :: loose := if_pos ⟨lo, hi⟩
      have after := box_sim d k136 pck t0 (ap ▸ ag) real
      by_cases last : j = 51
      · have e : apart (j + 1) = loose := if_neg (by omega)
        exact .inl (e ▸ after)
      have e : apart (j + 1) = .x6 :: loose := if_pos ⟨by omega, by omega⟩
      refine .inr ⟨at41 (j + 1) rfl (by omega) (by omega) (by omega) (by omega), e ▸ after,
        fun q => ?_⟩
      have p := ahead (by omega) (by omega)
      have j42 : j = 42 := by
        have w := congrArg BitVec.toNat (Option.some.inj (p.1.symm.trans q))
        unfold boxAt at w
        simp only [BitVec.toNat_ofNat] at w
        omega
      exact after_lui d (j42 ▸ pck)
  · have ag : Agree loose m.s y := by
      rcases alike with a | ⟨⟨-, k, lo, hi, p⟩, -, -⟩
      · exact a
      refine absurd ?_ inbox
      have e : at_ = BitVec.ofNat 64 (boxAt + 4 * k) := Option.some.inj (hpc.symm.trans p)
      unfold InBoxText boxAt at *
      rw [e, BitVec.toNat_ofNat]
      omega
    have entry : at_ ∉ driverAt := by
      intro h
      have e : driverAt = [image.putn, image.blkInit, image.blkIo] := by decide +kernel
      rw [e] at h
      refine nd at_ ?_ ⟨hpc, priv⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h
      · exact .inr (.inr h)
      · exact .inl h
      · exact .inr (.inl h)
    obtain ⟨pc_, w, i, mm, p, mach, code, dec, plain, rdy⟩ :=
      known inbox entry (fun _ => Link.decideKnown)
    rcases rdy with rdy | rfl
    · obtain ⟨E', ready, no6⟩ := rdy loose loose_sub_ noX6
      obtain ⟨s', one, after, sub'⟩ :=
        cpu_machine ⟨⟨pc_, w, i, mm, p, mach, code, dec, plain, ready⟩⟩ loose_sub_ self ag real
      exact ⟨s', one, .inl (after.more (four sub' no6)),
        mono p mach code dec plain ready loose_sub_ one⟩
    · have ag' := agree_tick ag self a b c
      have mn := Restricted.Kernel.mach_next mach pc_
      have ex := exec_csrw_minstret mn
      let two := fun x : St => { next x pc_ with regs :=
        ((next x pc_).regs.insert .minstret 0#64).insert .minstret_increment (false : Bool) }
      have hh : (two m.s).regs.get? .hart_state = some (.HART_ACTIVE ()) := by
        show (((next m.s pc_).regs.insert .minstret 0#64).insert .minstret_increment false).get? _ = _
        rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]; exact mn.hart
      have hn : (two m.s).regs.get? .nextPC = some (BitVec.addInt pc_ 4) := by
        show (((next m.s pc_).regs.insert .minstret 0#64).insert .minstret_increment false).get? _ = _
        rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]
        exact Restricted.Kernel.next_npc m.s pc_
      have hi : (two m.s).regs.get? .minstret_increment = some false := by
        simp [two, Std.ExtDHashMap.get?_insert]
      have st := step_quiet mach code p dec plain ex hh hn hi
      obtain ⟨t0, t', one, real', after, -⟩ :=
        ClockSteps.step_minstret ag' loose_sub_ mach code p dec plain
      have e : t' = y' := by
        obtain ⟨n, w', f, h⟩ := real
        rw [Link.step_args _ (ag'.mach loose_sub_ mach), real'] at h
        injection h
      have e0 : t0 = _ := det mach (b := _) ⟨0, false, _, one⟩ ⟨0, false, _, st⟩
      refine ⟨t0, ⟨0, false, _, one⟩, .inl (e ▸ after), ?_⟩
      have more : ∀ q, m.s.regs.contains q = true → (next m.s pc_).regs.contains q = true :=
        fun q h => by unfold next; simp [Std.ExtDHashMap.contains_insert, h]
      rw [e0]
      refine ⟨fun q h => ?_, ?_⟩
      · show ((((next m.s pc_).regs.insert .minstret 0#64).insert .minstret_increment false).insert
          .PC _).contains q = true
        simp [Std.ExtDHashMap.contains_insert, more q h]
      · show ((((next m.s pc_).regs.insert .minstret 0#64).insert .minstret_increment false).insert
          .PC _).contains .minstret_increment = true
        simp [Std.ExtDHashMap.contains_insert]

omit good fit boot in
/-- the program's step: after the time step the two states are EQUAL -/
theorem program_state {m y : Mc} (i : Inv y m) (user : User y.s) (k : Tick)
    (alarm : ∀ c, y.s.regs.get? .mtimecmp = some c → k.2.2.2 = c) :
    User m.s ∧ tick m.s k = ticked y.s k.1 k.2.1 k.2.2.1 ∧
      m.s.regs.contains .minstret_increment = true := by
  have priv : m.s.regs.get? .cur_privilege = some .User :=
    (i.alike.get _ priv_loose.1 priv_loose.2).symm.trans user
  have ag : Agree loose m.s y.s := by
    rcases i.alike with a | ⟨⟨q, -⟩, -, -⟩
    · exact a
    rw [priv] at q; cases q
  have inc : m.s.regs.contains .minstret_increment = true := by
    rcases i.counts with c | ⟨q, -⟩
    · exact c
    rw [priv] at q; cases q
  refine ⟨priv, ?_, inc⟩
  obtain ⟨cmp, has⟩ : ∃ c, y.s.regs.get? .mtimecmp = some c := by
    have h := ag.regs.there _ (i.has .mtimecmp (by simp [needed]))
    rw [Std.ExtDHashMap.contains_eq_isSome_get?] at h
    exact Option.isSome_iff_exists.1 h
  have regs := synced (s := m.s) (t := y.s) (fun r h _ => ag.get r h)
    (ag.get .x6 (by decide +kernel)) k.1 k.2.1 k.2.2.1 cmp has
  rw [← alarm cmp has] at regs
  unfold tick
  unfold Restricted.Kernel.clocked ticked at regs ⊢
  have mem := ag.mem
  have rest := ag.rest
  obtain ⟨⟨sr, sc, sm, sg, sy, so⟩, _, _, _⟩ := m
  obtain ⟨⟨tr, tc, tm, tg, ty, to_⟩, _, _, _⟩ := y
  simp only at regs mem rest ⊢
  rw [regs, mem, rest.1, rest.2, show (tc : Unit) = sc from rfl]

/-- a step of the system (Machine mode) -/
theorem system_step {m y z : Mc} (reach : Reach image v u.blocks m0 m) (i : Inv y m)
    (priv : m.s.regs.get? .cur_privilege = some .Machine) (st : StepReal image v u.blocks y z) :
    ∃ m', Step image v u.blocks m m' ∧ Inv z m' := by
    by_cases driver : ∃ d ∈ [image.blkInit, image.blkIo, image.putn], atM m.s d
    · obtain ⟨d, hd, at_⟩ := driver
      exact driver_step good fit boot reach i d hd at_ st
    have nd : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM m.s d :=
      fun d hd h => driver ⟨d, hd, h⟩
    have nd' : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM y.s d :=
      fun d hd h => nd d hd ((i.alike.at_ d).1 h)
    cases st with
    | cpu a b c s' h _ round counts keeps =>
      obtain ⟨t, step, alike, there, inc⟩ := ours_step good fit boot reach priv i.alike nd h
      refine ⟨{ m with s := t, round := round },
        .cpu m t step nd round (fun q => ?_) (fun q => ?_), alike, i.disk, i.out, rfl,
        fun q h => there q (i.has q h), .inl inc⟩
      · rw [← i.round]; exact counts ((i.alike.at_ _).2 q)
      · rw [← i.round]; exact keeps (fun h => q ((i.alike.at_ _).1 h))
    | init _ a _ => exact absurd a (nd' _ (by simp))
    | io _ a _ => exact absurd a (nd' _ (by simp))
    | put _ a _ => exact absurd a (nd' _ (by simp))

/-- THE SIMULATION, from any state of today's machine that `x0` is alike -/
theorem simulation {x0 m1 : Mc} (from1 : Reach image v u.blocks m0 m1) (init : Inv x0 m1)
    {l : List (Option Tick)} {y : Mc} (run : RanReal image v u.blocks x0 l y) :
    ∃ m, Ran (Step image v u.blocks) m1 l m ∧ Inv y m := by
  /- the program's steps, idle or not -/
  have program : ∀ (m y : Mc) (k : Tick) (s' : St) (n : Nat) (w b : Bool), Inv y m → User y.s →
      try_step n w (ticked y.s k.1 k.2.1 k.2.2.1) = .ok b s' →
      m.s.regs.contains .minstret_increment = true →
      Inv { y with s := s' } { m with s := s' } := by
    intro m y k s' n w b i user e inc
    have uu : User (ticked y.s k.1 k.2.1 k.2.2.1) := by
      show (((y.s.regs.insert .mtime k.1).insert .mcycle k.2.1).insert .mip k.2.2.1).get? _ = _
      rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]
      exact user
    have p := (@step_spec Scope.all HooksOk.all n w b _ _ (Start.all uu) e).2.1.2.2.1
    have there : ∀ q, y.s.regs.contains q = true → s'.regs.contains q = true := fun q h =>
      present_contains p q (by
        show (((y.s.regs.insert .mtime k.1).insert .mcycle k.2.1).insert .mip k.2.2.1).contains q = true
        simp [Std.ExtDHashMap.contains_insert, h])
    have y_has : ∀ q, m.s.regs.contains q = true → y.s.regs.contains q = true := by
      rcases i.alike with a | ⟨_, a, _⟩ <;> exact a.regs.there
    exact ⟨.inl (agree_refl _ _), i.disk, i.out, i.round,
      fun q h => there q (y_has q (i.has q h)), .inl (there _ (y_has _ inc))⟩
  induction run with
  | here => exact ⟨m1, .here, init⟩
  | @instr l y s' b k _ user alarm e ih =>
    obtain ⟨m, ran, i⟩ := ih
    obtain ⟨um, eq, inc⟩ := program_state i user k alarm
    have u' : User (tick m.s k) :=
      (tick_get _ k _ (by decide) (by decide) (by decide) (by decide)).trans um
    refine ⟨{ m with s := s' }, ?_, program m y k s' _ _ _ i user e inc⟩
    rw [show l ++ [some k, none] = (l ++ [some k]) ++ [none] by simp]
    exact Ran.instr (y := { m with s := tick m.s k }) (.time k ran um) u' (by rw [eq]; exact e)
  | @wait l y w k _ user alarm e ih =>
    obtain ⟨m, ran, i⟩ := ih
    obtain ⟨um, eq, inc⟩ := program_state i user k alarm
    have u' : User (tick m.s k) :=
      (tick_get _ k _ (by decide) (by decide) (by decide) (by decide)).trans um
    obtain ⟨n, f, b, e'⟩ := id e
    refine ⟨{ m with s := idle (ticked y.s k.1 k.2.1 k.2.2.1) w }, ?_,
      program m y k _ _ _ _ i user e' inc⟩
    rw [← eq] at e ⊢
    exact Ran.wait (y := { m with s := tick m.s k }) (.time k ran um) u' e
  | @skip l y k _ user alarm there ih =>
    obtain ⟨m, ran, i⟩ := ih
    obtain ⟨um, eq, -⟩ := program_state i user k alarm
    have a : Agree loose m.s y.s := by
      rcases i.alike with a | ⟨⟨q, -⟩, -, -⟩
      · exact a
      rw [show _ = _ from um] at q; cases q
    refine ⟨{ m with s := tick m.s k }, .time k ran um,
      .inl ⟨⟨fun r h => ?_, fun r c => ?_⟩, a.mem, a.rest⟩, i.disk, i.out, i.round,
      fun r h => ?_, ?_⟩
    · have ne : ∀ q ∈ loose, r ≠ q := fun q m e => h (e ▸ m)
      show y.s.regs.get? r = (tick m.s k).regs.get? r
      rw [tick_get _ k r (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
        (ne _ (by decide))]
      exact a.regs.same r h
    · change (tick m.s k).regs.contains r = true at c
      rw [eq] at c
      simp only [ticked, Std.ExtDHashMap.contains_insert, Bool.or_eq_true, beq_iff_eq] at c
      rcases c with rfl | rfl | rfl | c
      · exact there _ (by simp)
      · exact there _ (by simp)
      · exact there _ (by simp)
      exact c
    · show (tick m.s k).regs.contains r = true
      simp [tick, Restricted.Kernel.clocked, Std.ExtDHashMap.contains_insert, i.has r h]
    · rcases i.counts with c | ⟨q, -⟩
      · exact .inl (by simp [tick, Restricted.Kernel.clocked, Std.ExtDHashMap.contains_insert, c])
      rw [show _ = _ from um] at q; cases q
  | @system l y z _ nu st ih =>
    obtain ⟨m, ran, i⟩ := ih
    have reach : Reach image v u.blocks m0 m := Restricted.Kernel.reach_of_ran from1 ran
    have same_priv := i.alike.get _ priv_loose.1 priv_loose.2
    have priv : m.s.regs.get? .cur_privilege = some .Machine := by
      rcases priv_of_reach good fit boot reach with h | h
      · exact h
      exact absurd (same_priv.trans h) nu
    have not_user : ¬ User m.s := fun h => by rw [show _ = _ from h] at priv; cases priv
    have one := system_step good fit boot reach i priv st
    obtain ⟨m', step, i'⟩ := one
    exact ⟨m', .system ran not_user step, i'⟩

end
end ClockReal

namespace ClockReal
open Box Restricted Restricted.Kernel ClockSteps

section
variable {u : Setup} {program : List UInt8} {x : Mc} (boot : BootFor MisaOk image u program x)
include boot

theorem boot_needed : ∀ r ∈ needed, x.s.regs.contains r = true := by
  obtain ⟨a, ⟨body, here⟩, -⟩ := boot.machine
  intro r hr
  refine boot.has r ?_
  simp only [needed, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
  obtain ⟨c, hc⟩ := body.mach.minstret
  obtain ⟨n, hn⟩ := body.nextPC
  rcases hr with (rfl | h) | rfl | rfl | rfl
  · exact contains_of_get body.mtimecmp
  · exact body.mach.xs r h
  · exact contains_of_get here
  · exact contains_of_get hn
  · exact contains_of_get hc

theorem boot_counts : x.s.regs.get? .cur_privilege = some .Machine ∧ pc x.s = some image.start := by
  obtain ⟨a, ⟨body, -⟩, -⟩ := boot.machine
  exact ⟨(noMenv_get _ _ (by decide)).symm.trans body.mach.priv, boot.at_start⟩

theorem inv_boot : Inv x x :=
  ⟨.inl (agree_refl _ _), rfl, rfl, rfl, boot_needed boot, .inr (boot_counts boot)⟩

end

/-- zeroing the clock registers keeps the description, but for those two of them -/
theorem noClock_rep {x : Mc} {a : A} (r : Rep x.s a) :
    Rep (noClock x).s
      { a with mtime := 0#64, mip := 0#64, rest := fun q => (noClock x).s.regs.get? q } := by
  obtain ⟨body, here⟩ := r
  have get : ∀ q : Register, Register.mtime ≠ q → Register.mcycle ≠ q → Register.mip ≠ q →
      (noClock x).s.regs.get? q = x.s.regs.get? q := fun q h1 h2 h3 => by
    show (((x.s.regs.insert .mtime 0#64).insert .mcycle 0#64).insert .mip 0#64).get? q = _
    rw [get_put _ _ _ _ h3, get_put _ _ _ _ h2, get_put _ _ _ _ h1]
  have keep : ∀ (q : Register) (v : RegisterType q), Register.mtime ≠ q → Register.mcycle ≠ q →
      Register.mip ≠ q → x.s.regs.get? q = some v → (noClock x).s.regs.get? q = some v :=
    fun q v h1 h2 h3 e => (get q h1 h2 h3).trans e
  have has : ∀ (q : Register), Register.mtime ≠ q → Register.mcycle ≠ q → Register.mip ≠ q →
      (∃ v, x.s.regs.get? q = some v) → ∃ v, (noClock x).s.regs.get? q = some v :=
    fun q h1 h2 h3 ⟨v, e⟩ => ⟨v, keep q v h1 h2 h3 e⟩
  have m := body.mach
  have mip : (noClock x).s.regs.get? .mip = some 0#64 := by
    show (((x.s.regs.insert .mtime 0#64).insert .mcycle 0#64).insert .mip 0#64).get? .mip = _
    simp [Std.ExtDHashMap.get?_insert]
  have mtime : (noClock x).s.regs.get? .mtime = some 0#64 := by
    show (((x.s.regs.insert .mtime 0#64).insert .mcycle 0#64).insert .mip 0#64).get? .mtime = _
    rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]
    simp [Std.ExtDHashMap.get?_insert]
  have mach : Mach (noClock x).s a.m :=
    { priv := keep _ _ (by decide) (by decide) (by decide) m.priv
      hart := keep _ _ (by decide) (by decide) (by decide) m.hart
      misa := m.misa.of (get _ (by decide) (by decide) (by decide))
      mstatus := keep _ _ (by decide) (by decide) (by decide) m.mstatus
      mie0 := m.mie0, mprv := m.mprv, sxl := m.sxl
      mcountinhibit := keep _ _ (by decide) (by decide) (by decide) m.mcountinhibit
      minstretcfg := keep _ _ (by decide) (by decide) (by decide) m.minstretcfg
      minstret := has _ (by decide) (by decide) (by decide) m.minstret
      mideleg := has _ (by decide) (by decide) (by decide) m.mideleg
      mip := ⟨_, mip⟩
      mie := has _ (by decide) (by decide) (by decide) m.mie
      sig_meip := has _ (by decide) (by decide) (by decide) m.sig_meip
      sig_seip := has _ (by decide) (by decide) (by decide) m.sig_seip
      elp := keep _ _ (by decide) (by decide) (by decide) m.elp
      mseccfg := keep _ _ (by decide) (by decide) (by decide) m.mseccfg
      htif := keep _ _ (by decide) (by decide) (by decide) m.htif
      pma := keep _ _ (by decide) (by decide) (by decide) m.pma
      xs := Proven.xpresent_insert (Proven.xpresent_insert (Proven.xpresent_insert m.xs)) }
  refine ⟨?_, keep _ _ (by decide) (by decide) (by decide) here⟩
  exact
    { mach := mach
      x := fun i => by
        refine Eq.trans ?_ (body.x i)
        show Proven.xval (((x.s.regs.insert .mtime 0#64).insert .mcycle 0#64).insert .mip 0#64) i = _
        rw [Proven.xval_insert_other (by decide), Proven.xval_insert_other (by decide),
          Proven.xval_insert_other (by decide)]
      mem := body.mem
      mscratch := keep _ _ (by decide) (by decide) (by decide) body.mscratch
      mtvec := keep _ _ (by decide) (by decide) (by decide) body.mtvec
      medeleg := keep _ _ (by decide) (by decide) (by decide) body.medeleg
      mideleg := keep _ _ (by decide) (by decide) (by decide) body.mideleg
      satp := keep _ _ (by decide) (by decide) (by decide) body.satp
      senvcfg := keep _ _ (by decide) (by decide) (by decide) body.senvcfg
      mepc := keep _ _ (by decide) (by decide) (by decide) body.mepc
      mcause := keep _ _ (by decide) (by decide) (by decide) body.mcause
      mtval := keep _ _ (by decide) (by decide) (by decide) body.mtval
      mtime := mtime
      mtimecmp := keep _ _ (by decide) (by decide) (by decide) body.mtimecmp
      cfg := keep _ _ (by decide) (by decide) (by decide) body.cfg
      pa := keep _ _ (by decide) (by decide) (by decide) body.pa
      menvcfg := keep _ _ (by decide) (by decide) (by decide) body.menvcfg
      tlb := keep _ _ (by decide) (by decide) (by decide) body.tlb
      mip := mip
      mie := keep _ _ (by decide) (by decide) (by decide) body.mie
      mcounteren := keep _ _ (by decide) (by decide) (by decide) body.mcounteren
      minstret := keep _ _ (by decide) (by decide) (by decide) body.minstret
      nextPC := has _ (by decide) (by decide) (by decide) body.nextPC
      rest := fun _ _ => rfl }

/-- the state with its clock registers at 0 is also a start -/
theorem boot_noClock {F u program x} (boot : BootFor F image u program x) :
    BootFor F image u program (noClock x) := by
  obtain ⟨a, r, rest⟩ := boot.machine
  have get : ∀ q : Register, Register.mtime ≠ q → Register.mcycle ≠ q → Register.mip ≠ q →
      (noClock x).s.regs.get? q = x.s.regs.get? q := fun q h1 h2 h3 => by
    show (((x.s.regs.insert .mtime 0#64).insert .mcycle 0#64).insert .mip 0#64).get? q = _
    rw [get_put _ _ _ _ h3, get_put _ _ _ _ h2, get_put _ _ _ _ h1]
  have swap : noMenv (noClock x).s = (noClock { x with s := noMenv x.s }).s := by
    unfold noMenv noClock ticked
    dsimp only
    congr 1
    refine Std.ExtDHashMap.ext_get? (fun q => ?_)
    show ((((x.s.regs.insert .mtime 0#64).insert .mcycle 0#64).insert .mip 0#64).insert
        .menvcfg 0#64).get? q
      = ((((x.s.regs.insert .menvcfg 0#64).insert .mtime 0#64).insert .mcycle 0#64).insert
        .mip 0#64).get? q
    simp only [Std.ExtDHashMap.get?_insert]
    cases q <;> rfl
  have zeroed := noClock_rep (x := { x with s := noMenv x.s }) r
  rw [← swap] at zeroed
  refine
    { misa := by
        obtain ⟨m, e, ok⟩ := boot.misa
        exact ⟨m, (get .misa (by decide) (by decide) (by decide)).trans e, ok⟩
      menv := by
        obtain ⟨o, e, z⟩ := boot.menv
        exact ⟨o, (get .menvcfg (by decide) (by decide) (by decide)).trans e, z⟩
      machine := ⟨_, zeroed, rest⟩
      hart0 := (get .mhartid (by decide) (by decide) (by decide)).trans boot.hart0
      at_start := by
        unfold Restricted.Kernel.pc
        rw [get .PC (by decide) (by decide) (by decide)]
        exact boot.at_start
      code := boot.code
      input := boot.input
      window := boot.window
      devices := ⟨boot.devices.1, boot.devices.2.1, fun b h => boot.devices.2.2 b
        ((get .htif_tohost_base (by decide) (by decide) (by decide)).symm.trans h)⟩
      fresh := boot.fresh
      ram := boot.ram }

/-- `Logged.here`, and with it `Simulates` -/
theorem logged_here [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] (v : Driver)
    (good : v.Good) (u : Setup) (program : List UInt8) (x : Mc) (l : List (Option Tick)) (y : Mc)
    (fit : Fits image u) (boot : BootFor MisaOk image u program x) (r : RanReal image v u.blocks x l y) :
    ∃ m, Ran (Step image v u.blocks) x l m ∧ Rel image y m := by
  obtain ⟨m, ran, i⟩ := simulation good fit boot .here (inv_boot boot) r
  exact ⟨m, ran, Alike.rel i⟩

/-- `Logged.down`, for a start that has `mcycle` (`Boot` does not say so, and without it the
statement fails: `noClock` adds the register, and `Rel.there` wants it in the real state) -/
theorem logged_down [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] (v : Driver)
    (good : v.Good) (u : Setup) (program : List UInt8) (x : Mc) (l : List (Option Tick)) (y : Mc)
    (fit : Fits image u) (boot : BootFor MisaOk image u program x)
    (mcycle : x.s.regs.contains .mcycle = true) (r : RanReal image v u.blocks x l y) :
    ∃ m, Ran (Step image v u.blocks) (noClock x) l m ∧ Rel image y m := by
  obtain ⟨a, ⟨body, -⟩, -⟩ := boot.machine
  have boot' := boot_noClock boot
  have init : Inv x (noClock x) := by
    refine ⟨.inl ⟨⟨fun q h => ?_, fun q h => ?_⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      boot_needed boot', .inr (boot_counts boot')⟩
    · simp only [loose, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      show x.s.regs.get? q =
        (((x.s.regs.insert .mtime 0#64).insert .mcycle 0#64).insert .mip 0#64).get? q
      rw [get_put _ _ _ _ (Ne.symm h.2.2.1), get_put _ _ _ _ (Ne.symm h.2.1),
        get_put _ _ _ _ (Ne.symm h.1)]
    · change (((x.s.regs.insert .mtime 0#64).insert .mcycle 0#64).insert .mip 0#64).contains q = true
        at h
      simp only [Std.ExtDHashMap.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | rfl | rfl | h
      · exact boot.has _ (contains_of_get body.mip)
      · exact mcycle
      · exact boot.has _ (contains_of_get body.mtime)
      · exact h
  obtain ⟨m, ran, i⟩ := simulation good fit boot' .here init r
  exact ⟨m, ran, Alike.rel i⟩

theorem simulates [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    Simulates image (StepReal image) := by
  intro v good u program x0 x fit boot r
  obtain ⟨l, run⟩ := (runs_iff_ran _ _ _ _ _).1 r
  obtain ⟨m, ran, rel⟩ := logged_here v good u program x0 l x fit boot.ok run
  exact ⟨m, (reach_iff_ran _ _ _ _ _).2 ⟨l, ran⟩, rel⟩

/-- `changes_nothing` and `no_panic` on the machine with a moving clock -/
theorem changes_nothing_real [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    ∀ (v : Driver), v.Good → ∀ u program x y, Fits image u → Boot image u program x →
      Runs (StepReal image v u.blocks) x y → ∀ b, ¬ may u.write b → y.disk b = x.disk b := by
  intro v good u program x y fit boot r b nw
  obtain ⟨m, reach, rel⟩ := simulates v good u program x y fit boot r
  rw [rel.disk]
  exact Link.changes_nothing v good u program x m fit boot reach b nw

theorem no_panic_real [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    ∀ (v : Driver), v.Good → ∀ u program x y, Fits image u → Boot image u program x →
      Runs (StepReal image v u.blocks) x y → ¬ atM y.s image.panic := by
  intro v good u program x y fit boot r h
  obtain ⟨m, reach, rel⟩ := simulates v good u program x y fit boot r
  exact Link.no_panic v good u program x m fit boot reach ((rel_at rel _).1 h)

end ClockReal

#print axioms ClockReal.simulates
#print axioms ClockReal.logged_down
