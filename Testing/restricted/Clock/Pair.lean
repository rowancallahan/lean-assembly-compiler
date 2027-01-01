/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The pairing the other way: a step of today's machine in Machine mode can be matched by a step of
the moving-clock machine, whatever the clocks show. -/
import Clock.Stuck
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace ClockReal
open Box Restricted Restricted.Kernel ClockSteps
open Proven (xval xset)

/-- after a driver's call of today's machine, the moving-clock state built from it is alike -/
theorem inv_driver {x y y' : Mc} (i : Inv x y)
    (kept : ∀ q ∈ moved, y.s.regs.contains q = true)
    (there : ∀ q, y.s.regs.contains q = true → y'.s.regs.contains q = true)
    (csr : ∀ q : Register, q ∉ Proven.xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret →
      q ≠ .minstret_increment → y'.s.regs.get? q = y.s.regs.get? q)
    (ag : Agree loose y.s x.s) : Inv (next_ x y') y' := by
  have same : ∀ q, q ∉ moved → y'.s.regs.get? q = y.s.regs.get? q := fun q out => by
    simp only [moved, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    obtain ⟨h1, h2, h3, h4, h5⟩ := out
    exact csr q h1 h2 h3 h4 h5
  have keep : ∀ q, y'.s.regs.contains q = true → (after x.s y'.s).regs.contains q = true :=
    fun q h => by
      rw [contains_after]
      by_cases m : q ∈ moved
      · simp [m, h]
      have o : y.s.regs.contains q = true := by
        rw [Std.ExtDHashMap.contains_eq_isSome_get?, ← same q m,
          ← Std.ExtDHashMap.contains_eq_isSome_get?]
        exact h
      simp [ag.regs.there q o]
  refine ⟨.inl ⟨⟨fun q h => ?_, keep⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl,
    fun q h => there q (i.has q h), .inl (there _ (kept _ (by simp [moved])))⟩
  show (after x.s y'.s).regs.get? q = y'.s.regs.get? q
  rw [get_after]
  split
  · rename_i m
    have c := there q (kept q m)
    rw [Std.ExtDHashMap.contains_eq_isSome_get?] at c
    obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 c
    rw [e]; rfl
  rename_i out
  rw [same q out]
  exact ag.get q h

/-- THE PAIRING: today's machine steps in Machine mode, then the moving-clock machine can take the
same step, and for an instruction of ours with any `mtime`, `mcycle`, `mip` -/
theorem pair_machine [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v : Driver}
    (good : v.Good) {u : Setup} {program : List UInt8} {m0 x y y' : Mc} (fit : Fits image u)
    (boot : Boot image u program m0) (r : Reach image v u.blocks m0 y) (i : Inv x y)
    (priv : y.s.regs.get? .cur_privilege = some .Machine)
    (st : Step image v u.blocks y y') (ta tb tc : BitVec 64) :
    ∃ x', StepReal image v u.blocks x x' ∧ Inv x' y' ∧
      ((∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM y.s d) →
        StepTo (ticked x.s ta tb tc) x'.s ∧
        /- the alarm, by the instruction at `pc` -/
        ∀ pc w i mm, y.s.regs.get? .PC = some pc → Code y.s pc w → Mach y.s mm →
          (∀ v, Mach v mm → ext_decode w v = .ok i v) → Alarm i (ticked x.s ta tb tc) x'.s) := by
  have drivers : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], atM y.s d →
      Agree loose y.s x.s ∧ ∀ q ∈ moved, y.s.regs.contains q = true := by
    intro d hd at_
    have out : d ∉ [image.start] ∧ ¬ InBoxText d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> decide +kernel
    refine ⟨?_, ?_⟩
    · rcases i.alike with a | ⟨⟨-, k, lo, hi, p⟩, -, -⟩
      · exact a
      refine absurd ?_ out.2
      have e : d = BitVec.ofNat 64 (boxAt + 4 * k) := Option.some.inj (at_.1.symm.trans p)
      unfold InBoxText boxAt at *
      rw [e, BitVec.toNat_ofNat]
      omega
    have inc : y.s.regs.contains .minstret_increment = true := by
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
  cases st with
  | cpu s' h nd round counts keeps =>
    obtain ⟨xs, real, alarm⟩ := can_step good fit boot r priv i.alike nd ta tb tc
    obtain ⟨t, one, alike, there, inc⟩ := ours_step good fit boot r priv i.alike nd real
    obtain ⟨_, mach⟩ := mach_of_reach good fit boot r priv nd
    have e : s' = t := det mach h one
    subst e
    have nd' : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM x.s d :=
      fun d hd a => nd d hd ((i.alike.at_ d).1 a)
    refine ⟨{ x with s := xs, round := round }, .cpu x _ _ _ xs real nd' _ (fun a => ?_)
      (fun a => ?_), ⟨alike, i.disk, i.out, rfl, fun q h => there q (i.has q h), .inl inc⟩,
      fun _ => ⟨real, alarm⟩⟩
    · rw [i.round]; exact counts ((i.alike.at_ _).1 a)
    · rw [i.round]; exact keeps (fun h => a ((i.alike.at_ _).2 h))
  | init _ at_ h =>
    obtain ⟨ag, kept⟩ := drivers _ (by simp) at_
    exact ⟨_, .init _ _ ((i.alike.at_ _).2 at_)
      (init_weaker (back_init ag kept h.there h i.disk i.out i.round)),
      inv_driver i kept h.there h.csr ag, fun n => absurd at_ (n _ (by simp))⟩
  | io _ at_ h =>
    obtain ⟨ag, kept⟩ := drivers _ (by simp) at_
    have asked := asked_of_reach good fit boot r at_
    exact ⟨_, .io _ _ ((i.alike.at_ _).2 at_)
      (io_weaker (back_io ag kept (h asked).ret.there h i.disk i.out i.round)),
      inv_driver i kept (h asked).ret.there (h asked).ret.csr ag,
      fun n => absurd at_ (n _ (by simp))⟩
  | put _ at_ h =>
    obtain ⟨ag, kept⟩ := drivers _ (by simp) at_
    exact ⟨_, .put _ _ ((i.alike.at_ _).2 at_)
      (put_weaker (back_put ag kept h.ret.there h i.disk i.out i.round)),
      inv_driver i kept h.ret.there h.ret.csr ag, fun n => absurd at_ (n _ (by simp))⟩
  | time user => rw [priv] at user; cases user

/-! ## box.S's words 39 to 43: the alarm is the clock read at word 40 plus the slice (`a3`)

For a moving-clock state `x` that pairs with `y`. At word 43 the alarm itself is `alarm_43`. Every
other step of `pair_machine` moves `mtimecmp` only by a store to the timer (`Alarm`). -/

/-- one step of `x`, from what `execute` does to one register -/
theorem real_xset {x x' t : St} {m pc w i} (mach : Mach x m) (code : Code x pc w)
    (hpc : x.regs.get? .PC = some pc) (dec : ∀ u, Mach u m → ext_decode w u = .ok i u)
    (plain : is_lpad_instruction i = false) (rd : Fin 32) (v : BitVec 64)
    (rd0 : rd = 5 ∨ rd = 6)
    (e : execute i (next x pc) = .ok (.Retire_Success ())
      { next x pc with regs := xset (next x pc).regs rd v })
    (st : StepTo x t) (e' : x' = t) :
    xval x'.regs 5 = (if rd = 5 then v else xval x.regs 5) ∧
    xval x'.regs 6 = (if rd = 6 then v else xval x.regs 6) ∧ xval x'.regs 13 = xval x.regs 13 := by
  subst e'
  obtain ⟨c, hc⟩ := mach.minstret
  have n := Restricted.Kernel.mach_next mach pc
  have keep : ∀ q : Register, q ∉ Proven.xregs →
      (xset (next x pc).regs rd v).get? q = (next x pc).regs.get? q := fun q h => get_xset _ _ _ _ h
  have st' := step_way (t := { next x pc with regs := xset (next x pc).regs rd v })
    (n := BitVec.addInt pc 4) (r := c) mach code hpc dec plain e
    ((keep _ (by decide)).trans n.hart)
    ((keep _ (by decide)).trans (Restricted.Kernel.next_npc x pc))
    ((keep _ (by decide)).trans (by unfold next; simp [Std.ExtDHashMap.get?_insert, hc]))
    ((keep _ (by decide)).trans (by unfold next; simp [Std.ExtDHashMap.get?_insert]))
  have same := det mach st ⟨0, false, _, st'⟩
  rw [same]
  rcases rd0 with rfl | rfl <;>
    simp [Proven.xval, Proven.xset, next, Std.ExtDHashMap.get?_insert]

theorem slice_words [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v : Driver}
    (good : v.Good) {u : Setup} {program : List UInt8} {m0 x y : Mc} (fit : Fits image u)
    (boot : Boot image u program m0) (r : Reach image v u.blocks m0 y) (i : Inv x y)
    (priv : y.s.regs.get? .cur_privilege = some .Machine) {k : Nat} (k39 : 39 ≤ k) (k42 : k ≤ 42)
    (at_ : y.s.regs.get? .PC = some (BitVec.ofNat 64 (boxAt + 4 * k))) (ta tb tc : BitVec 64)
    (x' : St) (real : StepTo (ticked x.s ta tb tc) x')
    /- word 40 reads through t0, which word 39 sets -/
    (t0 : k = 40 → xval x.s.regs 5 = 0x200C000#64) :
    (k = 39 → xval x'.regs 5 = 0x200C000#64) ∧
    (k = 40 → xval x'.regs 6 = ta) ∧
    (k = 41 → xval x'.regs 6 = xval x.s.regs 6 + xval x.s.regs 13) ∧
    (k = 42 → xval x'.regs 6 = xval x.s.regs 6) ∧
    xval x'.regs 13 = xval x.s.regs 13 := by
  have ag : ∃ E, Agree E y.s x.s ∧ E ⊆ ClockSteps.loose ∧ loose ⊆ E ∧ E ⊆ .x6 :: loose := by
    rcases i.alike with a | ⟨-, a, -⟩
    · exact ⟨_, a, loose_sub_, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
    · exact ⟨_, a, x6_loose, List.subset_cons_self _ _, fun _ h => h⟩
  obtain ⟨E, ag, sub, low, high⟩ := ag
  have same : ∀ j : Fin 32, j = 5 ∨ j = 13 → xval x.s.regs j = xval y.s.regs j := by
    intro j hj
    refine (ag.more high).x x6_loose j (.inl ?_)
    rcases hj with rfl | rfl <;> decide
  have ag' := agree_tick ag low ta tb tc
  obtain ⟨-, at', hpc, -, -, -, box⟩ :=
    here_of_reach v good u program m0 y fit Link.nanoDoes boot r priv
  have e : at' = BitVec.ofNat 64 (boxAt + 4 * k) := Option.some.inj (hpc.symm.trans at_)
  obtain ⟨_, d⟩ := box (by
    rw [e]; unfold InBoxText boxAt
    rw [BitVec.toNat_ofNat]
    omega)
  obtain ⟨w, hk, ins, mm, -, p, mach, code, dec, plain, fine, -⟩ := d.why
  have wk : w = k := by
    have w136 : w < 136 := by simpa [boxCode] using hk
    have q := congrArg BitVec.toNat (Option.some.inj (p.symm.trans at_))
    unfold boxAt at q
    simp only [BitVec.toNat_ofNat] at q
    omega
  subst w
  have k136 : k < boxInstr.length := by rw [boxInstr_length]; omega
  have ins_eq : ins = boxInstr[k] := by
    have h := (dec y.s mach).symm.trans (box_decodes k hk y.s mm mach)
    injection h
  let pc_ := BitVec.ofNat 64 (boxAt + 4 * k)
  have hx : Mach (ticked x.s ta tb tc) mm := ag'.mach sub mach
  have codex : Code (ticked x.s ta tb tc) pc_ boxCode[k] := ag'.code sub code
  have pcx : (ticked x.s ta tb tc).regs.get? .PC = some pc_ :=
    (ag'.fixed sub _ (by decide)).trans p
  have tx : ∀ j : Fin 32, xval (ticked x.s ta tb tc).regs j = xval x.s.regs j := fun j => by
    unfold ticked
    simp (discharger := decide) [Proven.xval_insert_other]
  have nx : ∀ j : Fin 32, xval (next (ticked x.s ta tb tc) pc_).regs j = xval x.s.regs j :=
    fun j => by
      rw [← tx j]
      unfold next
      simp (discharger := decide) [Proven.xval_insert_other]
  have mn := Restricted.Kernel.mach_next hx pc_
  have go : ∀ (rd : Fin 32) (val : BitVec 64), rd = 5 ∨ rd = 6 →
      execute ins (next (ticked x.s ta tb tc) pc_) = .ok (.Retire_Success ())
        { next (ticked x.s ta tb tc) pc_ with
          regs := xset (next (ticked x.s ta tb tc) pc_).regs rd val } →
      xval x'.regs 5 = (if rd = 5 then val else xval x.s.regs 5) ∧
      xval x'.regs 6 = (if rd = 6 then val else xval x.s.regs 6) ∧
      xval x'.regs 13 = xval x.s.regs 13 := by
    intro rd val h ex
    have q := real_xset hx codex pcx dec plain rd val h ex real rfl
    rw [tx, tx, tx] at q
    exact q
  have four : k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 := by omega
  rcases four with rfl | rfl | rfl | rfl
  · have ie : ins = .Make_instruction_U (.UTYPE (8204#20, reg 5#5, .LUI)) := ins_eq.trans (by rfl)
    have q := go 5 (sign_extend (m := 64) (8204#20 ++ 0#12)) (.inl rfl)
      (by rw [ie]; exact exec_lui mn 8204#20 5#5)
    refine ⟨fun _ => by rw [q.1, if_pos rfl]; decide +kernel, nofun, nofun, nofun, q.2.2⟩
  · have ie : ins = .Make_instruction_L (.LOAD (4088#12, reg 5#5, reg 6#5, false, 8)) :=
      ins_eq.trans (by rfl)
    have t0 := t0 rfl
    have addr : xval y.s.regs 5 + (4088#12).signExtend 64 = 0x200BFF8#64 := by
      rw [← same 5 (.inl rfl), t0]; decide +kernel
    have noX6 : Register.x6 ∉ loose := by decide +kernel
    obtain ⟨E', ready⟩ := fine loose loose_sub_ noX6
    rw [ie] at ready
    have ny : ∀ j : Fin 32, xval (next y.s pc_).regs j = xval y.s.regs j := fun j => by
      unfold next
      simp (discharger := decide) [Proven.xval_insert_other]
    have pm : PmpFree (next y.s pc_) 0x200BFF8#64 8 (.Load .Data) := by
      cases ready
      case ld_mtime => assumption
      case ld =>
        rename_i z d word o hz
        rw [show (5#5 : BitVec 5).toFin = (5 : Fin 32) from rfl, ny, addr] at hz
        have := d.low
        rw [← hz] at this
        exact absurd this (by decide)
    have time : (next (ticked x.s ta tb tc) pc_).regs.get? .mtime = some ta := by
      unfold next ticked
      simp [Std.ExtDHashMap.get?_insert]
    have q := go 6 ta (.inr rfl) (by
      rw [ie]
      exact exec_ld_mtime mn 4088#12 5#5 6#5 ta
        (by rw [show (5#5 : BitVec 5).toFin = (5 : Fin 32) from rfl, nx, t0]; decide +kernel)
        ((ag'.next pc_).pmpFree sub pm) time)
    exact ⟨nofun, fun _ => q.2.1, nofun, nofun, q.2.2⟩
  · have ie : ins = .Make_instruction_R (.RTYPE (reg 13#5, reg 6#5, reg 6#5, .ADD)) :=
      ins_eq.trans (by rfl)
    have q := go 6 (xval x.s.regs 6 + xval x.s.regs 13) (.inr rfl) (by
      rw [ie, exec_add mn 13#5 6#5 6#5, nx, nx]
      rfl)
    exact ⟨nofun, nofun, fun _ => q.2.1, nofun, q.2.2⟩
  · have ie : ins = .Make_instruction_U (.UTYPE (8196#20, reg 5#5, .LUI)) := ins_eq.trans (by rfl)
    have q := go 5 (sign_extend (m := 64) (8196#20 ++ 0#12)) (.inl rfl)
      (by rw [ie]; exact exec_lui mn 8196#20 5#5)
    exact ⟨nofun, nofun, nofun, fun _ => q.2.1, q.2.2⟩
/-- word 43, `sd t1, 0(t0)`: the alarm is what `x` has in t1 -/
theorem alarm_43 [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v : Driver}
    (good : v.Good) {u : Setup} {program : List UInt8} {m0 x y : Mc} (fit : Fits image u)
    (boot : Boot image u program m0) (r : Reach image v u.blocks m0 y) (i : Inv x y)
    (priv : y.s.regs.get? .cur_privilege = some .Machine)
    (at_ : y.s.regs.get? .PC = some (BitVec.ofNat 64 (boxAt + 4 * 43))) (ta tb tc : BitVec 64)
    (x' : St)
    /- the alarm clause of `pair_machine` -/
    (alarm : ∀ pc w i mm, y.s.regs.get? .PC = some pc → Code y.s pc w → Mach y.s mm →
      (∀ v, Mach v mm → ext_decode w v = .ok i v) → Alarm i (ticked x.s ta tb tc) x') :
    x'.regs.get? .mtimecmp = some (xval x.s.regs 6) := by
  have t0 := t0_of_reach good fit boot r priv at_
  have ag : Agree (.x6 :: loose) y.s x.s := by
    rcases i.alike with a | ⟨-, a, -⟩
    · exact a.more (List.subset_cons_self _ _)
    · exact a
  have x5 : xval x.s.regs 5 = 0x2004000#64 := (ag.x x6_loose 5 (.inl (by decide))).trans t0
  obtain ⟨-, at', hpc, -, -, -, box⟩ :=
    here_of_reach v good u program m0 y fit Link.nanoDoes boot r priv
  have e : at' = BitVec.ofNat 64 (boxAt + 4 * 43) := Option.some.inj (hpc.symm.trans at_)
  obtain ⟨_, d⟩ := box (by rw [e]; unfold InBoxText boxAt; decide)
  obtain ⟨w, hk, ins, mm, -, p, mach, code, dec, -⟩ := d.why
  have w43 : w = 43 := by
    have w136 : w < 136 := by simpa [boxCode] using hk
    have q := congrArg BitVec.toNat (Option.some.inj (p.symm.trans at_))
    unfold boxAt at q
    simp only [BitVec.toNat_ofNat] at q
    omega
  subst w
  have ie : ins = .Make_instruction_S (.STORE (0#12, reg 6#5, reg 5#5, 8)) := by
    have h := (dec y.s mach).symm.trans (box_decodes 43 hk y.s mm mach)
    have h2 : ins = boxInstr[43]'(by decide +kernel) := by injection h
    exact h2.trans (by rfl)
  have al := alarm _ _ _ _ p code mach dec
  have tx : ∀ j : Fin 32, xval (ticked x.s ta tb tc).regs j = xval x.s.regs j := fun j => by
    unfold ticked
    simp (discharger := decide) [Proven.xval_insert_other]
  have reg6 : timerReg (ticked x.s ta tb tc) ins = some 6 := by
    rw [ie]
    show (if xval (ticked x.s ta tb tc).regs 5 + (0#12).signExtend 64 = 0x2004000#64
      then some (6 : Fin 32) else none) = some 6
    rw [tx, x5, if_pos (by decide +kernel)]
  unfold Alarm at al
  rw [reg6] at al
  exact al.trans (congrArg some (tx 6))

#print axioms pair_machine
#print axioms slice_words
#print axioms alarm_43

end ClockReal
