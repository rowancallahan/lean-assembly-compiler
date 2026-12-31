-- SPDX-License-Identifier: GPL-2.0-only
import Same
import Begins
/-! # What is claimed of a base: at each wait the screen shows the picture of the state
Said of the abstract machine of ../../proofs/Machine.lean; `exec_ok` (code/Bytes.lean) says that the bytes do the same on Kraken's x86-64. -/
namespace Asm
open Code
variable {F : Firm} {P : Progs}
/-- what happened from wait `j` on, `n` events. `ev`: what an event is; in the specification `event` -/
def events (ev : Happen → Desk.Event) (F : Firm) (j n : Nat) : List Desk.Event := (List.range' j n).map fun i => ev (F.happens i)
theorem events_add (ev : Happen → Desk.Event) (F : Firm) (j n : Nat) : events ev F 0 (j + n) = events ev F 0 j ++ events ev F j n := by unfold events; rw [← List.map_append, ← List.range'_append_1, Nat.zero_add]
/-- the picture after `n` events: line `Y`, as bytes for the screen. `x`: the files, behind what the firmware says of the screen -/
def pictureAfter (ev : Happen → Desk.Event) (F : Firm) (x : List UInt8) (w : Nat) (n Y : Nat) : List UInt8 := Desk.seen x w F.high (Desk.after (Desk.filesOf x) w F.high Desk.first (events ev F 0 n)) Y
/-- **at each wait so far the screen was the picture**: each byte of each line; of wait number `n` it is the picture after the `n` events before it. `w`: how many pixels are in a line -/
def Pictures (ev : Happen → Desk.Event) (F : Firm) (x : List UInt8) (w : Nat) : List Screen → Prop
  | [] => True
  | sc :: t => (∀ Y X, Y < F.high → X < 4 * w → sc (Y * (4 * F.step) + X) = (pictureAfter ev F x w t.length Y).getD X 0) ∧ Pictures ev F x w t
/-- where the machine comes to: it goes on, `n` waits are behind it, and all pictures were right; or STOP, but only if the firmware is not `Able` -/
def Comes' (ev : Happen → Desk.Event) (F : Firm) (x : List UInt8) (w n : Nat) (W : World) : Prop := (W.code = behind loop ∧ (W.seen.length = n ∧ Pictures ev F x w W.seen)) ∨ (W.code = behind 215 ∧ ¬F.Able)
/-- the end does not hold at the start already: there the machine is at the first instruction, not behind a wait and not at STOP. So `Leads` cannot be true by `here` -/
theorem not_yet {ev : Happen → Desk.Event} {F : Firm} {x : List UInt8} {w n : Nat} {c : Cpu} {s : Screen} : ¬ Comes' ev F x w n ⟨prog, c, s, []⟩ := by
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · exact absurd (congrArg List.length h) (show prog.length ≠ (behind loop).length by decide +kernel)
  · exact absurd (congrArg List.length h) (show prog.length ≠ (behind 215).length by decide +kernel)
theorem seen_len (x : List UInt8) (w h : Nat) (s : Desk.State) (l : Nat) : (Desk.seen x w h s l).length = 4 * w := Desk.drawn_len ..
/-- what the programs get to know: the screen, as the firmware says, and the files that lie in the image -/
def given (F : Firm) (files : List UInt8) : List UInt8 := List.replicate 64 0 ++ (Desk.le4 (F.w4 (F.info + 4)) ++ (Desk.le4 F.high ++ (Desk.le4 F.step ++ Desk.le4 (F.w4 (F.info + 12))))) ++ List.replicate 432 0 ++ files
/-- what is wanted of the firmware, the programs, the files and the start. `setup`: of the files and of the size of the screen, computed by desk/test/Table.lean. `ticks`: a time has 16 bytes -/
structure Env (F : Firm) (P : Progs) (files : List UInt8) (c : Cpu) : Prop where
  apart : F.Apart
  means : Means P
  ticks : ∀ k t, F.happens k = .tick (some t) → t.length = 16
  small : files.length ≤ 1048576
  handed : Handed F P files c
  setup : Desk.Setup (given F files) (F.w4 (F.info + 4)) F.high
  wide : F.w4 (F.info + 4) ≤ F.step
/-- **what is claimed of a base whose code is `code`**: from its first instruction on, for any `n`: the machine comes to its `n`-th wait and behind it, and at each wait on the way every byte of the picture was on the screen; or it says STOP, and that only if the firmware is not `Able`. Whatever keys and ticks come, and whatever GetTime says or that it fails -/
def Claim (code : List Ins) : Prop := ∀ (F : Firm) (P : Progs) (files : List UInt8) (c : Cpu) (s : Screen) (n : Nat), Env F P files c → Leads F P (Pictures event F (given F files) (F.w4 (F.info + 4))) (Comes' event F (given F files) (F.w4 (F.info + 4)) n) ⟨code, c, s, []⟩
/-! ## It can fail -/
/-- **a screen that stays as it is although a tick brought a new time is not what `Pictures` says**, if a pane shows the clock -/
theorem stale_is_wrong {x : List UInt8} {w : Nat} {sc : Screen} {l : List Screen} {t : List UInt8} (S : Desk.Setup x w F.high) (ht : t.length = 16) (hh : F.happens l.length = .tick (some t))
    (reads : (Desk.fontOf x (Desk.four x 512)).Reads) (s : Desk.State) (hs : s = Desk.after (Desk.filesOf x) w F.high Desk.first (events event F 0 l.length)) (ok : s.Ok (Desk.filesOf x)) (new : Desk.showTime t ≠ Desk.showTime s.time)
    (i : Nat) (hi : i < (s.tree.rects ⟨0, 0, w, F.high⟩).length) (is : (Desk.filesOf x).kind (s.tree.panes.getD i Desk.list).what = 1)
    (room : 16 * Desk.at' x (Desk.four x 512) + 4 ≤ ((s.tree.rects ⟨0, 0, w, F.high⟩)[i]).w ∧ 3 * Desk.at' x (Desk.four x 512 + 1) + Desk.at' x 529 + 6 ≤ ((s.tree.rects ⟨0, 0, w, F.high⟩)[i]).h ∧ 0 < Desk.at' x (Desk.four x 512) ∧ 0 < Desk.at' x (Desk.four x 512 + 1)) : ¬ Pictures event F x w (sc :: sc :: l) := by
  rintro ⟨a, b, _⟩
  have e : Desk.after (Desk.filesOf x) w F.high Desk.first (events event F 0 (l.length + 1)) = { s with time := t } := by
    rw [events_add, hs, show events event F l.length 1 = [.tick t] by unfold events; simp [hh, event]]; unfold Desk.after; rw [List.foldl_append]; rfl
  obtain ⟨Y, hY, ne⟩ := Desk.must_draw x w F.high S s ok t ht reads new i hi is room
  refine ne (Desk.same_list (by rw [seen_len, seen_len]) fun X hX => ?_)
  rw [seen_len] at hX
  have a := a Y X hY hX; have b := b Y X hY hX; unfold pictureAfter at a b; rw [List.length_cons, e] at a; rw [← hs] at b; rw [← b, ← a]
end Asm
