-- SPDX-License-Identifier: GPL-2.0-only
import Right
import ScreenClaim
/-! # A base that throws away what the clock says: the claim is false of it, from the second wait on
Here `prog` is the base with one mistake (`LATE` in ../../base.py): behind a tick it writes down a key 0, which changes nothing. All else is as in the right one, and so are the statements. The first picture is right, so only a claim about later waits notices it. -/
namespace Asm
open Code
variable {F : Firm} {P : Progs}
theorem two_differ {x : List UInt8} {w : Nat} {t : List Screen} (other : ∃ Y < F.high, pictureAfter made F x w 1 Y ≠ pictureAfter event F x w 1 Y) (l : t.length = 2) (g1 : Pictures made F x w t) (g2 : Pictures event F x w t) : False := by
  match t, l with
  | [b, a], _ =>
    obtain ⟨Y, hY, ne⟩ := other
    refine ne (Desk.same_list (by unfold pictureAfter; rw [seen_len, seen_len]) fun X hX => ?_)
    unfold pictureAfter at hX; rw [seen_len] at hX; exact (g1.1 Y X hY hX).symm.trans (g2.1 Y X hY hX)
/-- **the claim is false** wherever it can be asked, if the first wait ends with a tick after which another line belongs on the screen -/
theorem late_wrong {files c s} (E : Env F P files c) (able : F.Able) (C : Clear F P) (other : ∃ Y < F.high, pictureAfter made F (given F files) (F.w4 (F.info + 4)) 1 Y ≠ pictureAfter event F (given F files) (F.w4 (F.info + 4)) 1 Y) :
    ¬ Leads F P (Pictures event F (given F files) (F.w4 (F.info + 4))) (Comes' event F (given F files) (F.w4 (F.info + 4)) 2) ⟨prog, c, s, []⟩ := fun L => by
  obtain ⟨w', q, g1, g2⟩ := both C (machine_does E 2) L trivial trivial
  have two : w'.seen.length = 2 := by
    rcases q with (⟨_, l, _⟩ | ⟨_, ne⟩) | (⟨_, l, _⟩ | ⟨_, ne⟩)
    · exact l
    · exact absurd able ne
    · exact l
    · exact absurd able ne
  exact two_differ other two g1 g2
theorem late_is_wrong : ¬ Claim prog := fun h => by
  refine late_wrong env0 able0 clear0 ?_ (h F0 P0 files0 c0 (fun _ => 0) 2 env0)
  have w : F0.w4 (F0.info + 4) = 80 := by decide +kernel
  have hi : F0.high = 80 := by decide +kernel
  rw [w]
  obtain ⟨Y, hY, ne⟩ := tick_shows
  refine ⟨Y, by rw [hi]; exact hY, fun e => ne ?_⟩
  have e2 : Desk.after (Desk.filesOf (given F0 files0)) 80 80 Desk.first (events made F0 0 1) = Desk.first := key_nothing
  unfold pictureAfter at e; rw [hi, e2] at e; exact e.symm
end Asm
