/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The machine with a moving clock is not stuck in Machine mode, and a round of today's machine
carries over to it. -/
import Clock.Induct
import Clock.Back
import Clock.Alarm
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace ClockReal
open Box Restricted Restricted.Kernel ClockSteps
open Proven (xval xset)

section
variable {I : Image} {blocks : UInt64} {m z x : Mc} (ag : Agree loose m.s x.s)
  (kept : ∀ q ∈ moved, m.s.regs.contains q = true)
  (there : ∀ q, m.s.regs.contains q = true → z.s.regs.contains q = true)
include ag kept there

theorem after_get (q : Register) (h : q ∈ moved) :
    (after x.s z.s).regs.get? q = z.s.regs.get? q := by
  have c := there q (kept q h)
  rw [Std.ExtDHashMap.contains_eq_isSome_get?] at c
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 c
  rw [get_after, if_pos h, e]; rfl

theorem back_reg (j : Fin 32) : reg (after x.s z.s) j = reg z.s j :=
  after_reg x.s z.s (fun q h => there q (kept q (List.mem_append_left _ h))) j

omit kept there in
theorem same_reg (j : Fin 32) (h : j ≠ 6 := by decide) : reg x.s j = reg m.s j :=
  ag.x loose_sub j (.inl h)

omit kept there in
theorem same_six : reg x.s 6 = reg m.s 6 :=
  ag.x loose_sub 6 (.inr (by decide +kernel))

omit kept there in
theorem same_all (j : Fin 32) : reg x.s j = reg m.s j :=
  ag.x loose_sub j (.inr (by decide +kernel))

theorem back_kept (q : Register) (h1 : q ∉ Proven.xregs) (h2 : q ≠ .PC) (h3 : q ≠ .nextPC)
    (h4 : q ≠ .minstret) (h5 : q ≠ .minstret_increment) :
    (after x.s z.s).regs.get? q = x.s.regs.get? q := by
  rw [get_after, if_neg]
  simp only [moved, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨h1, h2, h3, h4, h5⟩

theorem back_returns (d : Returns m.s z.s) : Returns x.s (after x.s z.s) where
  back := by
    have p := after_get ag kept there .PC (by decide)
    unfold Restricted.Kernel.pc
    rw [p, same_all ag 1]; exact d.back
  saved := fun j h => by
    rw [back_reg ag kept there, same_all ag]; exact d.saved j h
  csr := back_kept ag kept there
  there := fun q h => by
    show (after x.s z.s).regs.contains q = true
    rw [contains_after, h, Bool.or_true]
  bytes := fun a h => d.bytes a (by rw [← ag.mem]; exact h)

theorem back_init (d : InitDoes I blocks m z) (disk : x.disk = m.disk) (out : x.out = m.out)
    (round : x.round = m.round) : InitDoes I blocks x (next_ x z) where
  ret := fun j h => by
    show reg (after x.s z.s) j = reg x.s j
    rw [back_reg ag kept there, same_all ag]; exact d.ret j h
  back := by
    show pc (after x.s z.s) = some (reg x.s 1)
    unfold Restricted.Kernel.pc
    rw [after_get ag kept there .PC (by decide), same_all ag 1]; exact d.back
  csr := back_kept ag kept there
  there := fun q h => by
    show (after x.s z.s).regs.contains q = true
    rw [contains_after, h, Bool.or_true]
  bytes := fun a h => d.bytes a (by rw [← ag.mem]; exact h)
  blocks := by
    show (reg (after x.s z.s) 27).toNat = blocks.toNat
    rw [back_reg ag kept there]; exact d.blocks
  mem := fun a o => by
    show z.s.mem[a]? = x.s.mem[a]?
    rw [ag.mem]; exact d.mem a o
  rest := ⟨d.rest.1.trans disk.symm, d.rest.2.1.trans out.symm, d.rest.2.2.trans round.symm⟩

theorem back_io {v : Driver} (d : IoDoes I v blocks m z) (disk : x.disk = m.disk)
    (out : x.out = m.out) (round : x.round = m.round) : IoDoes I v blocks x (next_ x z) := by
  intro asked
  have r10 := same_all ag 10
  have r11 := same_all ag 11
  have asked' : Asked blocks m := by unfold Asked at asked ⊢; rw [← r10, ← r11]; exact asked
  have g := d asked'
  have ra := back_reg ag kept there
  have same : ∀ areas, SameOutside m.s z.s areas → SameOutside x.s (after x.s z.s) areas :=
    fun areas h a o => by
      show z.s.mem[a]? = x.s.mem[a]?
      rw [ag.mem]; exact h a o
  exact
    { ret := back_returns ag kept there g.ret
      read := fun q => by
        obtain ⟨dk, s, q'⟩ := g.read (r10.symm.trans q)
        refine ⟨dk.trans disk.symm, same _ s, ?_⟩
        show match v.read (x.round - 1) x.disk (reg x.s 11).toNat.toUInt64 with
          | some b => reg (after x.s z.s) 10 = 0 ∧ Holds (after x.s z.s) I.blockbuf.toNat b.toList
          | none => reg (after x.s z.s) 10 ≠ 0
        rw [round, disk, r11, ra 10]
        exact q'
      write := fun q => by
        obtain ⟨s, w⟩ := g.write (fun e => q (r10.trans e))
        refine ⟨same _ s, fun b h => ?_⟩
        have := w b (fun i hi => by rw [← ag.mem]; exact h i hi)
        show (next_ x z).disk = (v.write (x.round - 1) x.disk (reg x.s 11).toNat.toUInt64 b).1 ∧
          (reg (after x.s z.s) 10 = 0 ↔
            (v.write (x.round - 1) x.disk (reg x.s 11).toNat.toUInt64 b).2 = true)
        rw [round, disk, r11, ra 10]
        exact this
      rest := ⟨g.rest.1.trans out.symm, g.rest.2.trans round.symm⟩ }

theorem back_put (d : PutDoes m z) (disk : x.disk = m.disk) (out : x.out = m.out)
    (round : x.round = m.round) : PutDoes x (next_ x z) where
  ret := back_returns ag kept there d.ret
  mem := by
    show z.s.mem = x.s.mem
    rw [d.mem, ag.mem]
  out := by
    obtain ⟨l, len, h, o⟩ := d.out
    refine ⟨l, ?_, fun i hi => ?_, o.trans (by rw [out])⟩
    · rw [same_all ag 11]; exact len
    · rw [same_all ag 10, ag.mem]; exact h i hi
  rest := ⟨d.rest.1.trans disk.symm, d.rest.2.trans round.symm⟩
end

/-- `Alarm` for the word at `pc`, whoever decoded it -/
theorem alarm_named {s u t : St} {pc w i mm} (hpc : s.regs.get? .PC = some pc) (code : Code s pc w)
    (mach : Mach s mm) (dec : ∀ v, Mach v mm → ext_decode w v = .ok i v) (al : Alarm i u t) :
    ∀ pc' w' i' mm', s.regs.get? .PC = some pc' → Code s pc' w' → Mach s mm' →
      (∀ v, Mach v mm' → ext_decode w' v = .ok i' v) → Alarm i' u t := by
  intro pc' w' i' mm' hpc' code' mach' dec'
  have e : pc' = pc := Option.some.inj (hpc'.symm.trans hpc)
  subst e
  have m : mm' = mm := Option.some.inj (mach'.mstatus.symm.trans mach.mstatus)
  subst m
  have ww : w' = w := by
    have b0 := Option.some.inj (code'.b0.symm.trans code.b0)
    have b1 := Option.some.inj (code'.b1.symm.trans code.b1)
    have b2 := Option.some.inj (code'.b2.symm.trans code.b2)
    have b3 := Option.some.inj (code'.b3.symm.trans code.b3)
    have four : ∀ x : BitVec 32, x = x.extractLsb' 24 8 ++ x.extractLsb' 16 8 ++
        x.extractLsb' 8 8 ++ x.extractLsb' 0 8 := fun x => by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      repeat' split
      all_goals (simp (discharger := omega) [decide_eq_true])
      all_goals (congr 1; omega)
    rw [four w', four w, b0, b1, b2, b3]
  subst ww
  have ii : i' = i := by
    have h := (dec' s mach).symm.trans (dec s mach)
    injection h
  subst ii
  exact al

/-- an instruction of ours can be taken, whatever the clocks and t1 hold -/
theorem can_step [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v : Driver}
    (good : v.Good) {u : Setup} {program : List UInt8} {m0 m : Mc} (fit : Fits image u)
    (boot : BootFor MisaOk image u program m0) {y : St} (r : Reach image v u.blocks m0 m)
    (priv : m.s.regs.get? .cur_privilege = some .Machine) (alike : Alike m.s y)
    (nd : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM m.s d) :
    ∀ ta tb tc : BitVec 64, ∃ y', StepTo (ticked y ta tb tc) y' ∧
      (∀ pc' w' i' mm', m.s.regs.get? .PC = some pc' → Code m.s pc' w' → Mach m.s mm' →
        (∀ v, Mach v mm' → ext_decode w' v = .ok i' v) → Alarm i' (ticked y ta tb tc) y') := by
  intro ta tb tc
  obtain ⟨-, at_, hpc, -, -, known, box⟩ :=
    here_of_reach v good u program m0 m fit Link.nanoDoes boot r priv
  have noX6 : Register.x6 ∉ loose := by decide +kernel
  have self : loose ⊆ loose := fun _ h => h
  have of_ready : ∀ {E E' pc_ w i mm}, Agree E m.s y → E ⊆ ClockSteps.loose → loose ⊆ E →
      m.s.regs.get? .PC = some pc_ → Mach m.s mm → Code m.s pc_ w →
      (∀ q, Mach q mm → ext_decode w q = .ok i q) → is_lpad_instruction i = false →
      ClockSteps.Ready E (next m.s pc_) mm i E' → ∃ y', StepTo (ticked y ta tb tc) y' ∧
      (∀ pc' w' i' mm', m.s.regs.get? .PC = some pc' → Code m.s pc' w' → Mach m.s mm' →
        (∀ v, Mach v mm' → ext_decode w' v = .ok i' v) → Alarm i' (ticked y ta tb tc) y') := by
    intro E E' pc_ w i mm ag sub l p mach code dec plain ready
    have ag' := agree_tick ag l ta tb tc
    have mn := Restricted.Kernel.mach_next mach pc_
    obtain ⟨both, sub'⟩ := ready_both ready (ag'.next pc_) sub mn
    obtain ⟨_, t', -, one, -, al⟩ :=
      alarm_step (fun _ e st => ready_alarm ready (ag'.next pc_) sub mn e st) ag' sub sub' mach code p
        dec plain both mach.minstret
    exact ⟨t', ⟨0, false, _, one⟩, alarm_named p code mach dec al⟩
  by_cases inbox : InBoxText at_
  · obtain ⟨t, d⟩ := box inbox
    obtain ⟨k, k136, pck, ⟨E', kn, -, -⟩, win, -⟩ := box_step d
    rcases alike with ag | ⟨⟨-, j, lo, hi, pj⟩, ag, x5⟩
    · obtain ⟨pc_, w, i, mm, p, mach, code, dec, plain, ready⟩ := kn.known
      exact of_ready ag loose_sub_ self p mach code dec plain ready
    have jk : j = k := by
      have q := congrArg BitVec.toNat (Option.some.inj (pj.symm.trans pck))
      unfold boxAt at q
      simp only [BitVec.toNat_ofNat] at q
      omega
    subst jk
    by_cases last : j = 51
    · subst last
      obtain ⟨w, hk, i, mm, -, p, mach, fetch, dec, plain, fine, -⟩ := d.why
      have w51 : w = 51 := by
        have w136 : w < 136 := by simpa [boxCode] using hk
        have q := congrArg BitVec.toNat (Option.some.inj (p.symm.trans pck))
        unfold boxAt at q
        simp only [BitVec.toNat_ofNat] at q
        omega
      subst w51
      have ii : i = .Make_instruction_L (.LOAD (48#12, reg 10#5, reg 6#5, false, 8)) := by
        have h := (dec m.s mach).symm.trans (box_decodes 51 hk m.s mm mach)
        have h2 : i = boxInstr[51]'(by decide +kernel) := by injection h
        exact h2.trans (by rfl)
      obtain ⟨E2, ready⟩ := fine loose loose_sub_ noX6
      rw [ii] at ready
      have mn := Restricted.Kernel.mach_next mach (BitVec.ofNat 64 (boxAt + 4 * 51))
      have ag' := agree_tick ag (List.subset_cons_of_subset _ self) ta tb tc
      have nx' := ag'.next (BitVec.ofNat 64 (boxAt + 4 * 51))
      cases ready
      case ld =>
        have both := ld_t1_both (E := loose) nx' x6_loose mn 48#12 10#5 _ _ (by assumption)
          (by assumption) (by assumption) (by decide)
        rw [← ii] at both
        have still : ∀ t', execute i (next (ticked y ta tb tc) (BitVec.ofNat 64 (boxAt + 4 * 51)))
            = .ok (.Retire_Success ()) t' →
            ((∀ imm r2 r1, i = .Make_instruction_S (.STORE (imm, reg r2, reg r1, 8)) →
              xval (next (ticked y ta tb tc) (BitVec.ofNat 64 (boxAt + 4 * 51))).regs r1.toFin
                + imm.signExtend 64 ≠ 0x2004000#64) →
              t'.regs.get? .mtimecmp = (next (ticked y ta tb tc)
                (BitVec.ofNat 64 (boxAt + 4 * 51))).regs.get? .mtimecmp) →
            Alarm i (next (ticked y ta tb tc) (BitVec.ofNat 64 (boxAt + 4 * 51))) t' :=
          fun t' _ st => by
            have none : timerReg (next (ticked y ta tb tc) (BitVec.ofNat 64 (boxAt + 4 * 51))) i
                = none := by rw [ii]; rfl
            unfold Alarm
            rw [none]
            exact st (fun _ _ _ h => by rw [ii] at h; cases h)
        obtain ⟨_, t', -, one, -, al⟩ := alarm_step still ag' x6_loose loose_sub_ mach fetch p dec
          plain both mach.minstret
        exact ⟨t', ⟨0, false, _, one⟩, alarm_named p fetch mach dec al⟩
      all_goals exact absurd ‹(10#5 : BitVec 5) = 5#5› (by decide)
    · have t0 : j = 43 → xval m.s.regs 5 = 0x2004000#64 := fun e => x5 (e ▸ pj)
      obtain ⟨E2, kn2, sub2, -⟩ := win lo (by omega) (fun q => t0 (by
        have w := congrArg BitVec.toNat (Option.some.inj (pck.symm.trans q))
        unfold boxAt at w
        simp only [BitVec.toNat_ofNat] at w
        omega))
      obtain ⟨pc_, w, i, mm, p, mach, code, dec, plain, ready⟩ := kn2.known
      exact of_ready ag x6_loose (List.subset_cons_of_subset _ self) p mach code dec plain ready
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
    · obtain ⟨E', ready, -⟩ := rdy loose loose_sub_ noX6
      exact of_ready ag loose_sub_ self p mach code dec plain ready
    · obtain ⟨_, t', -, one, -, still⟩ := ClockSteps.step_minstret
        (agree_tick ag self ta tb tc) loose_sub_ mach code p dec plain
      refine ⟨t', ⟨0, false, _, one⟩, alarm_named p code mach dec ?_⟩
      unfold Alarm
      exact still

/-- `NotStuckReal` -/
theorem not_stuck_real [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    NotStuckReal image := by
  intro v good u program x0 x fit boot run machine
  obtain ⟨l, ran⟩ := (runs_iff_ran _ _ _ _ _).1 run
  obtain ⟨m, mran, i⟩ := simulation good fit boot.ok .here (inv_boot boot.ok) ran
  have reach : Reach image v u.blocks x0 m := (reach_iff_ran _ _ _ _ _).2 ⟨_, mran⟩
  have priv : m.s.regs.get? .cur_privilege = some .Machine :=
    (i.alike.get _ priv_loose.1 priv_loose.2).symm.trans machine
  by_cases driver : ∃ d ∈ [image.blkInit, image.blkIo, image.putn], atM m.s d
  · obtain ⟨d, hd, at_⟩ := driver
    have out : d ∉ [image.start] ∧ ¬ InBoxText d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> decide +kernel
    have ag : Agree loose m.s x.s := by
      rcases i.alike with a | ⟨⟨-, k, lo, hi, p⟩, -, -⟩
      · exact a
      refine absurd ?_ out.2
      have e : d = BitVec.ofNat 64 (boxAt + 4 * k) := Option.some.inj (at_.1.symm.trans p)
      unfold InBoxText boxAt at *
      rw [e, BitVec.toNat_ofNat]
      omega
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
    obtain ⟨mz, step⟩ := (good_for_ever v good u program x0 m fit Link.nanoDoes boot.ok reach).2.2.1 priv
    have atx := (i.alike.at_ d).2 at_
    cases step with
    | cpu s' _ nd => exact absurd at_ (nd d hd)
    | init _ a h =>
      exact ⟨_, .init _ _ ((i.alike.at_ _).2 a)
        (init_weaker (back_init ag kept h.there h i.disk i.out i.round))⟩
    | io _ a h =>
      have asked := asked_of_reach good fit boot.ok reach a
      exact ⟨_, .io _ _ ((i.alike.at_ _).2 a)
        (io_weaker (back_io ag kept (h asked).ret.there h i.disk i.out i.round))⟩
    | put _ a h =>
      exact ⟨_, .put _ _ ((i.alike.at_ _).2 a)
        (put_weaker (back_put ag kept h.ret.there h i.disk i.out i.round))⟩
    | time user => rw [priv] at user; cases user
  · have nd : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM m.s d :=
      fun d hd h => driver ⟨d, hd, h⟩
    obtain ⟨y', one, -⟩ := can_step good fit boot.ok reach priv i.alike nd 0#64 0#64 0#64
    refine ⟨{ x with s := y', round := if pc x.s = some image.run then x.round + 1 else x.round },
      .cpu x _ _ _ y' one (fun d hd h => nd d hd ((i.alike.at_ d).1 h)) _ (fun a => ?_)
        (fun a => ?_)⟩
    · exact if_pos a.1
    · exact if_neg (fun e => a ⟨e, machine⟩)

/-- away from the drivers' entries the machine facts hold at every state in Machine mode -/
theorem mach_of_reach [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v : Driver}
    (good : v.Good) {u : Setup} {program : List UInt8} {m0 m : Mc} (fit : Fits image u)
    (boot : BootFor MisaOk image u program m0) (r : Reach image v u.blocks m0 m)
    (priv : m.s.regs.get? .cur_privilege = some .Machine)
    (nd : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM m.s d) : ∃ mm, Mach m.s mm := by
  obtain ⟨-, at_, hpc, -, -, known, box⟩ :=
    here_of_reach v good u program m0 m fit Link.nanoDoes boot r priv
  by_cases inbox : InBoxText at_
  · obtain ⟨_, d⟩ := box inbox
    obtain ⟨_, _, _, mm, -, -, mach, -⟩ := d.why
    exact ⟨mm, mach⟩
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
  obtain ⟨_, _, _, mm, -, mach, -⟩ := known inbox entry (fun _ => Link.decideKnown)
  exact ⟨mm, mach⟩

/-- every register that the induction asks for is there at every reachable state of today's -/
theorem has_of_reach [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v : Driver}
    (good : v.Good) {u : Setup} {program : List UInt8} {m0 m : Mc} (fit : Fits image u)
    (boot : BootFor MisaOk image u program m0) (r : Reach image v u.blocks m0 m) : Inv m m := by
  suffices h : (∀ q ∈ needed, m.s.regs.contains q = true) ∧
      (m.s.regs.contains .minstret_increment = true ∨
        (m.s.regs.get? .cur_privilege = some .Machine ∧ pc m.s = some image.start)) from
    ⟨.inl (agree_refl _ _), rfl, rfl, rfl, h.1, h.2⟩
  induction r with
  | here => exact ⟨boot_needed boot, .inr (boot_counts boot)⟩
  | more y z r one ih =>
    obtain ⟨has, counts⟩ := ih
    have i : Inv y y := ⟨.inl (agree_refl _ _), rfl, rfl, rfl, has, counts⟩
    have user_inc : y.s.regs.get? .cur_privilege = some .User →
        y.s.regs.contains .minstret_increment = true := fun u => by
      rcases counts with c | ⟨q, -⟩
      · exact c
      rw [u] at q; cases q
    have done : ∀ w : Mc, Inv w z → (∀ q, w.s = z.s → z.s.regs.contains q = w.s.regs.contains q) →
        True := fun _ _ _ => trivial
    have driver : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], atM y.s d →
        (∀ q, y.s.regs.contains q = true → z.s.regs.contains q = true) →
        (∀ q ∈ needed, z.s.regs.contains q = true) ∧
          (z.s.regs.contains .minstret_increment = true ∨
            (z.s.regs.get? .cur_privilege = some .Machine ∧ pc z.s = some image.start)) := by
      intro d hd at_ there
      refine ⟨fun q h => there q (has q h), .inl (there _ ?_)⟩
      rcases counts with c | ⟨-, c⟩
      · exact c
      have e : d = image.start := Option.some.inj (at_.1.symm.trans c)
      rw [e] at hd
      exact absurd hd (by decide +kernel)
    cases one with
    | cpu s' h nd round c k =>
      rcases priv_of_reach good fit boot r with priv | user
      · obtain ⟨y', real, -⟩ := can_step good fit boot r priv i.alike nd 0#64 0#64 0#64
        obtain ⟨t, one, -, there, inc⟩ := ours_step good fit boot r priv i.alike nd real
        obtain ⟨_, mach⟩ := mach_of_reach good fit boot r priv nd
        have e : s' = t := det mach h one
        subst e
        exact ⟨fun q h => there q (has q h), .inl inc⟩
      · obtain ⟨n, w, b, e⟩ := h
        have p := (@step_spec Scope.all HooksOk.all n w b _ _ (Start.all user) e).2.1.2.2.1
        exact ⟨fun q h => present_contains p q (has q h),
          .inl (present_contains p _ (user_inc user))⟩
    | init _ at_ h => exact driver _ (by simp) at_ h.there
    | io _ at_ h =>
      exact driver _ (by simp) at_ (h (asked_of_reach good fit boot r at_)).ret.there
    | put _ at_ h => exact driver _ (by simp) at_ h.ret.there
    | time user a b c d =>
      have there : ∀ q, y.s.regs.contains q = true →
          (Restricted.Kernel.clocked y.s a b c d).regs.contains q = true := fun q h => by
        show ((((y.s.regs.insert .mtime a).insert .mcycle b).insert .mip c).insert
          .mtimecmp d).contains q = true
        simp [Std.ExtDHashMap.contains_insert, h]
      exact ⟨fun q h => there q (has q h), .inl (there _ (user_inc user))⟩

/-- `First` is never at a state of the program: time could pass there for ever -/
theorem first_not_user {I v blocks post} {y : Mc} (h : First I v blocks post y) :
    y.s.regs.get? .cur_privilege ≠ some .User := by
  induction h with
  | here y a _ =>
    intro u
    have m : y.s.regs.get? .cur_privilege = some .Machine := by
      rcases a with a | a | a <;> exact a.2
    rw [u] at m; cases m
  | step y _ _ _ ih =>
    intro user
    refine ih _ (.time y user 0#64 0#64 0#64 0#64) ?_
    show ((((y.s.regs.insert .mtime 0#64).insert .mcycle 0#64).insert .mip 0#64).insert
      .mtimecmp 0#64).get? .cur_privilege = _
    rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide),
      get_put _ _ _ _ (by decide)]
    exact user

/-- at box.S's word 43 every reachable state of today's has the timer's address in t0 -/
theorem t0_of_reach [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v : Driver}
    (good : v.Good) {u : Setup} {program : List UInt8} {m0 m : Mc} (fit : Fits image u)
    (boot : BootFor MisaOk image u program m0) (r : Reach image v u.blocks m0 m)
    (priv : m.s.regs.get? .cur_privilege = some .Machine)
    (at43 : m.s.regs.get? .PC = some (BitVec.ofNat 64 (boxAt + 4 * 43))) :
    xval m.s.regs 5 = 0x2004000#64 := by
  obtain ⟨-, at_, hpc, -, -, -, box⟩ :=
    here_of_reach v good u program m0 m fit Link.nanoDoes boot r priv
  have e : at_ = BitVec.ofNat 64 (boxAt + 4 * 43) := Option.some.inj (hpc.symm.trans at43)
  obtain ⟨_, d⟩ := box (by rw [e]; unfold InBoxText boxAt; decide)
  obtain ⟨k, hk, _, _, -, p, -, -, -, -, -, -, timer⟩ := d.why
  have k43 : k = 43 := by
    have k136 : k < 136 := by simpa [boxCode] using hk
    have q := congrArg BitVec.toNat (Option.some.inj (p.symm.trans at43))
    unfold boxAt at q
    simp only [BitVec.toNat_ofNat] at q
    omega
  subst k43
  exact timer rfl

/-- `EndCarries` -/
theorem end_carries [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    EndCarries image := by
  intro v good u program x0 x y post fit boot run reach rel first
  have i : Inv x y := by
    have own := has_of_reach good fit boot.ok reach
    refine ⟨?_, rel.disk, rel.out, rel.round, own.has, own.counts⟩
    have same : ∀ q, q ∉ .x6 :: loose → x.s.regs.get? q = y.s.regs.get? q := fun q h =>
      rel.regs q (fun c => h (List.mem_cons_of_mem _ c)) (fun c => h (c ▸ List.mem_cons_self ..))
    rcases rel.t1 with t1 | ⟨priv, k, lo, hi, p⟩
    · refine .inl ⟨⟨fun q h => ?_, rel.there⟩, rel.mem, rel.rest⟩
      by_cases e : q = .x6
      · subst e; exact t1
      · exact rel.regs q h e
    have at_ : ∀ k < 52, image.decideEnd + BitVec.ofNat 64 (4 * k)
        = BitVec.ofNat 64 (boxAt + 4 * k) := by decide +kernel
    rw [at_ k (by omega)] at p
    have ag : Agree (.x6 :: loose) y.s x.s :=
      ⟨⟨same, rel.there⟩, rel.mem, rel.rest⟩
    exact .inr ⟨⟨priv, k, lo, hi, p⟩, ag, fun w => t0_of_reach good fit boot.ok reach priv w⟩
  clear rel
  induction first generalizing x with
  | here y arrived p =>
    have i' := i
    refine .here _ ?_ ⟨y, Alike.rel i', p⟩
    unfold Arrived at arrived ⊢
    rcases arrived with a | a | a
    · exact .inl ((i.alike.at_ _).2 a)
    · exact .inr (.inl ((i.alike.at_ _).2 a))
    · exact .inr (.inr ((i.alike.at_ _).2 a))
  | step y not_there some_ all ih =>
    have priv : y.s.regs.get? .cur_privilege = some .Machine := by
      rcases priv_of_reach good fit boot.ok reach with h | h
      · exact h
      exact absurd h (first_not_user (.step y not_there some_ all))
    have xpriv : x.s.regs.get? .cur_privilege = some .Machine :=
      (i.alike.get _ priv_loose.1 priv_loose.2).trans priv
    refine .step _ (fun a => not_there ?_)
      (not_stuck_real v good u program x0 x fit boot run xpriv) (fun x' st => ?_)
    · unfold Arrived at a ⊢
      rcases a with a | a | a
      · exact .inl ((i.alike.at_ _).1 a)
      · exact .inr (.inl ((i.alike.at_ _).1 a))
      · exact .inr (.inr ((i.alike.at_ _).1 a))
    obtain ⟨y', step, i'⟩ := system_step good fit boot.ok reach i priv st
    exact ih y' step x' (.more _ _ run st) (.more _ _ reach step) i'

theorem FirstReal.mono {I v blocks} {P Q : Mc → Prop} (f : ∀ z, P z → Q z) {x : Mc}
    (h : FirstReal I v blocks P x) : FirstReal I v blocks Q x := by
  induction h with
  | here x a p => exact .here x a (f x p)
  | step x n s _ ih => exact .step x n s ih

/-- `serves` on the machine with a moving clock: from where the program has come back, the system
does what is right, and gets there. The program's words `q` and memory `w` are those at `x`. -/
theorem serves_real [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    ∀ (v : Driver), v.Good → ∀ (u : Setup) program x0 x, Fits image u → Boot image u program x0 →
      Runs (StepReal image v u.blocks) x0 x → atM x.s 0x8000006c →
      ∀ q : List UInt64, q.length = 50 → Holds x.s image.P.toNat (Box.words q) →
      ∀ w : List UInt8, w.length = winSize → Holds x.s window w →
      FirstReal image v u.blocks (fun z => ∃ b,
        Shows image (if Restricted.Kernel.reg x.s 10 = 8 then image.stop else image.killed) x.round b z ∧
        Right v u (x.round - 1) (decide (Restricted.Kernel.reg x.s 10 = 8)) (callIn q)
          ⟨q, w, x.disk, x.out, false⟩ b) x := by
  intro v good u program x0 x fit boot run at_ q qlen hq w wlen hw
  obtain ⟨y, reach, rel⟩ := simulates v good u program x0 x fit boot run
  have aty : atM y.s 0x8000006c := (rel_at rel _).1 at_
  have not_late : ¬ Late image y.s := by
    rintro ⟨-, k, lo, hi, p⟩
    have e := Option.some.inj (aty.1.symm.trans p)
    have no : ∀ k < 52, (0x8000006c : BitVec 64) ≠ image.decideEnd + BitVec.ofNat 64 (4 * k) := by
      decide +kernel
    exact no k (by omega) e
  have holds : ∀ (n : Nat) (l : List UInt8), Holds x.s n l → Holds y.s n l := fun n l h j hj => by
    rw [← rel.mem]; exact h j hj
  have a10 : Restricted.Kernel.reg y.s 10 = Restricted.Kernel.reg x.s 10 := by
    have ag : Agree loose y.s x.s := by
      refine ⟨⟨fun r h => ?_, rel.there⟩, rel.mem, rel.rest⟩
      by_cases h6 : r = .x6
      · subst h6; exact rel.t1.resolve_right not_late
      · exact rel.regs r h h6
    exact (ag.x loose_sub 10 (.inl (by decide))).symm
  have served := Link.serves_all v good u program x0 y fit boot reach aty q qlen (holds _ _ hq)
    w wlen (holds _ _ hw)
  rw [a10, ← rel.round, ← rel.disk, ← rel.out] at served
  refine (end_carries v good u program x0 x y _ fit boot run reach rel served).mono (fun z h => ?_)
  obtain ⟨y', rel', b, shows_, right_⟩ := h
  refine ⟨b, ?_, right_⟩
  obtain ⟨len, words_, mlen, mem_, disk_, out_, where_, round_⟩ := shows_
  have back : ∀ (n : Nat) (l : List UInt8), Holds y'.s n l → Holds z.s n l := fun n l h j hj => by
    rw [rel'.mem]; exact h j hj
  refine ⟨len, back _ _ words_, mlen, back _ _ mem_, rel'.disk.trans disk_, rel'.out.trans out_,
    ?_, rel'.round.trans round_⟩
  rcases where_ with ⟨s, a⟩ | ⟨s, a⟩
  · exact .inl ⟨s, (rel_at rel' _).2 a⟩
  · exact .inr ⟨s, (rel_at rel' _).2 a⟩

#print axioms not_stuck_real
#print axioms t0_of_reach
#print axioms end_carries
#print axioms serves_real

end ClockReal
