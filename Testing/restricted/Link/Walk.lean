/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `Walk` (Link/Second.lean): box.S can give the program any alarm, by the clock it reads at word
40. So the program learns nothing on the moving-clock machine (`learns_nothing_real`). -/
import Link.Second
import Clock.BoxTable
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace ClockReal
open Box Restricted Restricted.Kernel ClockSteps
open Restricted.Kernel (pc)
open Proven (xval)

set_option maxRecDepth 1000000

/-- what the real machine holds before word `k` of box.S, on its way to the alarm `c` -/
structure Armed (c : BitVec 64) (k : Nat) (x : St) : Prop where
  w40 : k = 40 → xval x.regs 5 = 0x200C000#64
  w41 : k = 41 → xval x.regs 6 + xval x.regs 13 = c
  w42 : k = 42 ∨ k = 43 → xval x.regs 6 = c
  set : 44 ≤ k → x.regs.get? .mtimecmp = some c

def isStore8 : instruction → Bool
  | .Make_instruction_S (.STORE (_, _, _, 8)) => true
  | _ => false

theorem timer_none (u : St) (i : instruction) (h : isStore8 i = false) : timerReg u i = none := by
  unfold timerReg
  split
  · simp [isStore8] at h
  · rfl

/-- after word 43 no word of the way down stores eight bytes -/
theorem no_store : ∀ k, k < 78 → 44 ≤ k →
    (boxInstr[k]?.map isStore8) = some false := by decide +kernel

theorem goes_straight : ∀ k, k < 77 → (boxInstr[k]?.map straight) = some true := by
  decide +kernel

section
variable [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v : Driver} (good : v.Good)
  {u : Setup} {program : List UInt8} {m0 : Mc} (fit : Fits image u)
  (boot : BootFor MisaOk image u program m0) (clocks : ∀ q ∈ clockRegs, m0.s.regs.contains q = true)
include good fit boot

/-- no step of today's machine loses a register -/
theorem there_of_reach {m : Mc} (r : Reach image v u.blocks m0 m) :
    ∀ q, m0.s.regs.contains q = true → m.s.regs.contains q = true := by
  induction r with
  | here => exact fun _ h => h
  | more y z r one ih =>
    intro q h0
    have h := ih q h0
    have i := has_of_reach good fit boot r
    cases one with
    | cpu s' st nd round c k =>
      rcases priv_of_reach good fit boot r with priv | user
      · obtain ⟨y', real, -⟩ := can_step good fit boot r priv i.alike nd 0#64 0#64 0#64
        obtain ⟨t, one, -, there, -⟩ := ours_step good fit boot r priv i.alike nd real
        obtain ⟨_, mach⟩ := mach_of_reach good fit boot r priv nd
        have e : s' = t := det mach st one
        subst e
        exact there q h
      · obtain ⟨n, w, b, e⟩ := st
        have p := (@step_spec Scope.all HooksOk.all n w b _ _ (Start.all user) e).2.1.2.2.1
        exact present_contains p q h
    | init _ _ d =>
      exact d.there q h
    | io _ at_ d =>
      exact (d (asked_of_reach good fit boot r at_)).ret.there q h
    | put _ _ d => exact d.ret.there q h
    | time _ a b c d =>
      show (Restricted.Kernel.clocked y.s a b c d).regs.contains q = true
      unfold Restricted.Kernel.clocked
      simp [Std.ExtDHashMap.contains_insert, h]

include clocks

/-- from word `k` of box.S to the program, `n` instructions -/
theorem walk_box (c : BitVec 64) {Q : Mc → Prop} (users : ∀ z, Q z → User z.s) :
    ∀ n (s t : St), Via at_decideEnd.toNat n s t → User t → ∀ k, k + n = 78 → ∀ (m x : Mc),
      m.s = s → Reach image v u.blocks m0 m → Path image (Step image v u.blocks) Q m → Inv x m →
      s.regs.get? .PC = some (BitVec.ofNat 64 (boxAt + 4 * k)) →
      s.regs.get? .cur_privilege = some .Machine → Armed c k x.s →
      ∃ x' y, Q y ∧ RanReal image v u.blocks x [] x' ∧ Inv x' y ∧
        x'.s.regs.get? .mtimecmp = some c ∧ Clocked x' := by
  intro n
  induction n with
  | zero =>
    intro s t via ut k hk m x ms r path i at_ priv _
    cases via
    rw [show _ = _ from ut] at priv; cases priv
  | succ n ih =>
    intro s t via ut k hk m x ms r path i at_ priv armed
    obtain ⟨s1, did, rest⟩ : ∃ s1, Did at_decideEnd.toNat s s1 ∧
        Via at_decideEnd.toNat n s1 t := by
      cases via with
      | cons _ did rest => exact ⟨_, did, rest⟩
    subst ms
    have k78 : k < 78 := by omega
    obtain ⟨w, hw, ins, mm, -, p, mach, code, dec, plain, fine, next_, -⟩ := did.why
    have wk : w = k := by
      have w136 : w < 136 := by simpa [boxCode] using hw
      have e : at_decideEnd.toNat = boxAt := by decide +kernel
      have q := congrArg BitVec.toNat (Option.some.inj (p.symm.trans at_))
      rw [e] at q
      unfold boxAt at q
      simp only [BitVec.toNat_ofNat] at q
      omega
    subst wk
    have eb : at_decideEnd.toNat = boxAt := by decide +kernel
    have k136 : w < boxInstr.length := by rw [boxInstr_length]; omega
    have ins_eq : ins = boxInstr[w] := by
      have h := (dec m.s mach).symm.trans (box_decodes w hw m.s mm mach)
      injection h
    rw [eb] at p code
    /- the step of today's machine -/
    have out : ∀ a : BitVec 64, ¬ InBoxText a → ¬ atM m.s a := fun a o h => by
      have e : BitVec.ofNat 64 (boxAt + 4 * w) = a := Option.some.inj (at_.symm.trans h.1)
      refine o ?_
      rw [← e]
      unfold InBoxText boxAt
      rw [BitVec.toNat_ofNat]
      omega
    have nd : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM m.s d := fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> exact out _ (by decide +kernel)
    have notrun : ¬ atM m.s image.run := out _ (by decide +kernel)
    have step : Step image v u.blocks m { m with s := s1 } :=
      .cpu m s1 did.step nd m.round (fun h => absurd h notrun) (fun _ => rfl)
    have nu : ¬ User m.s := fun h => by rw [show _ = _ from h] at priv; cases priv
    /- the real one, with our clock at word 40 -/
    let ta : BitVec 64 := c - xval x.s.regs 13
    obtain ⟨x1, one, i1, how⟩ := pair_machine good fit boot r i priv step ta 0#64 0#64
    obtain ⟨real, alarm⟩ := how nd
    have al := alarm _ _ _ _ at_ code mach dec
    have nux : ¬ User x.s := fun h => nu <| by
      have e := i.alike.get .cur_privilege priv_loose.1 priv_loose.2
      exact e.symm.trans h
    have first : RanReal image v u.blocks x [] x1 := .system .here nux one
    have words : 39 ≤ w → w ≤ 42 →
        (w = 39 → xval x1.s.regs 5 = 0x200C000#64) ∧ (w = 40 → xval x1.s.regs 6 = ta) ∧
        (w = 41 → xval x1.s.regs 6 = xval x.s.regs 6 + xval x.s.regs 13) ∧
        (w = 42 → xval x1.s.regs 6 = xval x.s.regs 6) ∧ xval x1.s.regs 13 = xval x.s.regs 13 :=
      fun lo hi => slice_words good fit boot r i priv lo hi at_ ta 0#64 0#64 x1.s real armed.w40
    have armed1 : Armed c (w + 1) x1.s := by
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
      · exact (words (by omega) (by omega)).1 (by omega)
      · have q := words (by omega) (by omega)
        rw [q.2.1 (by omega), q.2.2.2.2]
        exact BitVec.sub_add_cancel c _
      · have q := words (by omega) (by omega)
        rcases e with e | e
        · rw [q.2.2.1 (by omega)]; exact armed.w41 (by omega)
        · rw [q.2.2.2.1 (by omega)]; exact armed.w42 (.inl (by omega))
      · by_cases h43 : w = 43
        · subst h43
          rw [alarm_43 good fit boot r i priv at_ ta 0#64 0#64 x1.s alarm]
          exact congrArg some (armed.w42 (.inr rfl))
        have st8 : isStore8 ins = false := by
          have h := no_store w k78 (by omega)
          rw [List.getElem?_eq_getElem k136, ← ins_eq] at h
          exact Option.some.inj h
        unfold Alarm at al
        rw [timer_none _ _ st8] at al
        refine al.trans ?_
        show (((x.s.regs.insert .mtime ta).insert .mcycle 0#64).insert .mip 0#64).get? .mtimecmp = _
        rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide),
          get_put _ _ _ _ (by decide)]
        exact armed.set (by omega)
    /- the path of today's goes on with that step -/
    have path1 : User s1 ∧ Q { m with s := s1 } ∨
        Path image (Step image v u.blocks) Q { m with s := s1 } := by
      cases path with
      | here _ q => exact absurd (users _ q) nu
      | step _ _ _ _ nxt =>
        exact .inr (nxt _ step)
    have r1 := Reach.more _ _ r step
    by_cases last : w = 77
    case pos =>
      have n0 : n = 0 := by omega
      subst n0
      cases rest
      have qy : Q { m with s := t } := by
        rcases path1 with ⟨_, q⟩ | path1
        · exact q
        cases path1 with
        | here _ q => exact q
        | step _ nu1 => exact absurd ut nu1
      refine ⟨x1, { m with s := t }, qy, first, i1, armed1.set (by omega), fun q hq => ?_⟩
      have has : m.s.regs.contains q = true := there_of_reach good fit boot r q (clocks q hq)
      have has1 := there_of_reach good fit boot r1 q (clocks q hq)
      rcases i1.alike with a | ⟨_, a, _⟩ <;> exact a.regs.there q has1
    have straight_ : straight ins = true := by
      have h := goes_straight w (by omega)
      rw [List.getElem?_eq_getElem k136, ← ins_eq] at h
      exact Option.some.inj h
    obtain ⟨np, nm⟩ := next_ straight_
    have path2 : Path image (Step image v u.blocks) Q { m with s := s1 } := by
      rcases path1 with ⟨us, _⟩ | path1
      · rw [show _ = _ from us] at nm; cases nm
      exact path1
    have at1 : s1.regs.get? .PC = some (BitVec.ofNat 64 (boxAt + 4 * (w + 1))) := by
      rw [np, eb]
      congr 1
      refine BitVec.eq_of_toNat_eq ?_
      simp only [BitVec.addInt, BitVec.toNat_add, BitVec.toNat_ofNat, boxAt]
      rw [show (BitVec.ofInt 64 4).toNat = 4 by decide]
      omega
    obtain ⟨x', y, qy, run, i', al', has⟩ := ih s1 t rest ut (w + 1) (by omega) { m with s := s1 }
      x1 rfl r1 path2 i1 at1 nm armed1
    exact ⟨x', y, qy, by simpa using first.append run, i', al', has⟩

end

/-- box.S gives the program any alarm -/
theorem walk [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] (v : Driver)
    (good : v.Good) (u : Setup) : Walk v u := by
  intro program m0 Q d x c fit boot clocks r door i users
  obtain ⟨⟨a, p0, w, start, ra⟩, path⟩ := door
  obtain ⟨t, via, box, -⟩ := box_trip_via start ra
  have e : at_decideEnd.toNat = boxAt := by decide +kernel
  have at_ : d.s.regs.get? .PC = some (BitVec.ofNat 64 (boxAt + 4 * 0)) := by
    rw [start.rep.2, start.pc, e]
    rfl
  exact walk_box good fit boot clocks c users 78 d.s t via box.user 0 rfl d x rfl r path i at_
    start.rep.1.mach.priv ⟨nofun, nofun, fun h => by omega, fun h => by omega⟩

/-- THE PROGRAM LEARNS NOTHING on the machine with a moving clock. -/
theorem learns_nothing_real [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    [LocalHooks Restricted.Kernel.window (Restricted.Kernel.window + winSize)] :
    LearnsNothingReal image :=
  learns_nothing_of_walk walk

end ClockReal
