/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- ONE ROUND does what `Box.perform` says: from the moment the box gives the processor back, every
run reaches the top of the loop again, or the end, and the disk, what was shown, the window and the
saved registers are then as `perform` makes them from what they were. -/
import Restricted.KernelSafe
open LeanRV64D LeanRV64D.Functions Sail

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Box

/-- every run from `x` gets to where a round ends (`Arrived`), never stuck on the way, and at the
first such state `post` holds -/
inductive First (v : Driver) (blocks : UInt64) (post : Mc → Prop) : Mc → Prop where
  | here (x : Mc) : Arrived image x.s → post x → First v blocks post x
  | step (x : Mc) : ¬ Arrived image x.s → (∃ y, Step image v blocks x y) →
      (∀ y, Step image v blocks x y → First v blocks post y) → First v blocks post x

/-- the instruction after `call down`: the program has just given the processor back -/
def afterDown : BitVec 64 := 0x8000006c

theorem holds_regs {s : St} {u : Setup} {p : List UInt64} (hp : p.length = 50)
    (h : Holds s 0x80100000 (encode u p)) : Holds s 0x80100028 (words p) := fun i hi => by
  have len : (words p).length = 400 := by rw [words_length, hp]
  have il : i < 400 := len ▸ hi
  have w := reg_word hp h (i / 8) (by omega) (i % 8) (by omega)
  rw [show 0x80100028 + 8 * (i / 8) + i % 8 = 0x80100028 + i by omega] at w
  have g := words_get p (i / 8) (i % 8) (by omega) (by omega)
  rw [show 8 * (i / 8) + i % 8 = i by omega] at g
  obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 g
  have d : p.getD (i / 8) 0 = p[i / 8]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [w, e, le8_bits _ _ (by omega), d]

theorem same_regs {s : St} {p q : List UInt64} (hp : p.length = 50) (hq : q.length = 50)
    (a : Holds s 0x80100028 (words p)) (b : Holds s 0x80100028 (words q)) : p = q := by
  refine List.ext_getElem (by omega) fun j h1 h2 => ?_
  have x := holds_word a j h1
  have y := holds_word b j h2
  have e := (wordAt_word x).symm.trans (wordAt_word y)
  exact UInt64.toBitVec_inj.1 e

/-- ONE ROUND. `q` are the program's registers as the box saved them, `w` its window. Only the
`call` and `answer` of the adapter are used. Call 8 is `ecall` from User mode; any other cause
ends the run. -/
theorem one_round [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    (v : Driver) (good : v.Good) (u : Setup) (program : List UInt8) (x y : Mc)
    (fit : Fits image u) (nano : NanoDoes image) (b : Boot image u program x)
    (r : Reach image v u.blocks x y) (at_ : atM y.s afterDown)
    {S : Type} (a : Adapter (List UInt64) S) (call : a.call = callIn) (answer : a.answer = answerP)
    (q : List UInt64) (hq : q.length = 50) (regs : Holds y.s image.P.toNat (words q))
    (w : List UInt8) (wl : w.length = winSize) (win : Holds y.s window w) :
    First v u.blocks (fun z => ∃ q' w' ended, q'.length = 50 ∧ Holds z.s image.P.toNat (words q') ∧
      w'.length = winSize ∧ Holds z.s window w' ∧
      (ended = false ∧ atM z.s image.run ∨
        ended = true ∧ atM z.s (if reg y.s 10 = 8 then image.stop else image.killed)) ∧
      z.round = y.round ∧
      (if reg y.s 10 = 8
        then perform a v (y.round - 1) ⟨q, w, y.disk, y.out, false⟩ (decideCall u (a.call q))
        else ⟨q, w, y.disk, y.out, true⟩) = ⟨q', w', z.disk, z.out, ended⟩) y := by
  have g := good_for_ever v good u program x y fit nano b r
  have e27 : afterDown = ip 27 := by decide +kernel
  have t : Trapped u y.s := g.2.2.2 (e27 ▸ at_)
  obtain ⟨p, hp, input, even⟩ := t.input
  have eP : image.P.toNat = 0x80100028 := by decide +kernel
  have pq : p = q := same_regs hp hq (holds_regs hp input) (eP ▸ regs)
  subst pq
  refine after_trap (G := First v u.blocks _)
    (fun c _ na ex n => .step c na ex n) (ad := a) (fun r x => by rw [answer]) good rfl fit nano
    y.s y t g.1 p hp input even w wl win (fun z done => ?_)
  rw [call]
  have eq : (if reg y.s 10 = 8
      then perform a v (y.round - 1) ⟨p, w, y.disk, y.out, false⟩ (decideCall u (callIn p))
      else ⟨p, w, y.disk, y.out, true⟩ : World (List UInt64)) =
      (if Proven.xval y.s.regs 10 = 8#64
      then perform a v (y.round - 1) ⟨p, w, y.disk, y.out, false⟩ (decideCall u (callIn p))
      else ⟨p, w, y.disk, y.out, true⟩) := rfl
  rw [eq]
  generalize (if Proven.xval y.s.regs 10 = 8#64
      then perform a v (y.round - 1) ⟨p, w, y.disk, y.out, false⟩ (decideCall u (callIn p))
      else ⟨p, w, y.disk, y.out, true⟩ : World (List UInt64)) = R at done ⊢
  have phase : R.stopped = false ∧ atM z.s image.run ∨
      R.stopped = true ∧ atM z.s (if reg y.s 10 = 8 then image.stop else image.killed) := by
    rcases done.phase with ⟨e, top⟩ | ⟨e, ending⟩
    · exact .inl ⟨e, top.here⟩
    · obtain ⟨z0, xs, m, h, _⟩ := ending.at_
      obtain ⟨m', mh⟩ := h.own.mach
      have ends : image.stop = ip 117 ∧ image.killed = ip 119 := by decide +kernel
      have at_ : (if reg y.s 10 = 8 then image.stop else image.killed) =
          ip (if Proven.xval y.s.regs 10 = 8#64 then 117 else 119) := by
        show _ = ip (if reg y.s 10 = 8 then 117 else 119)
        by_cases c : reg y.s 10 = 8
        · rw [if_pos c, if_pos c]; exact ends.1
        · rw [if_neg c, if_neg c]; exact ends.2
      exact .inr ⟨e, by rw [at_]; exact h.here, mh.priv⟩
  have there : Arrived image z.s := by
    rcases phase with ⟨_, h⟩ | ⟨_, h⟩
    · exact .inl h
    · split at h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  refine .here _ there ⟨R.regs, R.memory, R.stopped, done.rlen, ?_, done.wlen, done.window, phase,
    done.round, ?_⟩
  · rw [eP]; exact holds_regs done.rlen done.regs
  · rw [done.disk, done.out]

end Restricted.Kernel
