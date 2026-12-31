-- SPDX-License-Identifier: GPL-2.0-only
import Starts
import Round
import Witness
/-! # A base that waits before it has drawn anything: the claim is false of it
Here `prog` is the base with one mistake (`FIRST` in ../../base.py): its first record says "wait". All else is as in the right one, and so are the statements. -/
namespace Asm
open Code
variable {F : Firm} {P : Progs}
/-- what it does: at the first wait the screen is as it was before the start -/
theorem first_does {files c s} (E : Env F P files c) (able : F.Able) : Leads F P (fun t => t = [] ∨ t = [s]) (fun w => w.seen = [s]) ⟨prog, c, s, []⟩ := by
  refine starts E.apart E.small E.handed (fun ne => absurd able ne) fun w0 c B T => ?_
  have ob : Base.obey (outside F P) ⟨w0, []⟩ (Base.begin1.take 16) = .key ⟨w0, []⟩ := rfl
  rw [loop_first]; refine .through (l := [.num 11 V]) rfl (round E.apart T (fun Y X b _ _ h => by simp [Base.lit] at h) (fun h => by rw [ob] at h; cases h) (fun s' p' c' sc' h => by rw [ob] at h; cases h) (fun r' p' c' h => by rw [ob] at h; cases h) (fun _ => ⟨⟨.inr rfl, fun ne => absurd able.1 ne⟩, fun p' c' _ => .here rfl⟩))
/-- **so the claim is false** wherever it can be asked, if the screen did not show the picture before the start -/
theorem first_wrong {files c s} (E : Env F P files c) (able : F.Able) (C : Clear F P) (other : ¬ Pictures event F (given F files) (F.w4 (F.info + 4)) [s]) (n : Nat) (h : 0 < n) :
    ¬ Leads F P (Pictures event F (given F files) (F.w4 (F.info + 4))) (Comes' event F (given F files) (F.w4 (F.info + 4)) n) ⟨prog, c, s, []⟩ := fun L => by
  obtain ⟨w', q, g1, g2⟩ := both C (first_does E able) L (.inl rfl) trivial
  rcases q with q | ⟨_, l, _⟩ | ⟨_, ne⟩
  · rw [q] at g2; exact other g2
  · rcases g1 with e | e
    · rw [e] at l; exact absurd l (by simp; omega)
    · rw [e] at g2; exact other g2
  · exact ne able
theorem plus_one (b : UInt8) : b + 1 ≠ b := fun e => by have := congrArg UInt8.toNat e; rw [UInt8.toNat_add] at this; have := b.toNat_lt; simp at *
/-- a screen that is nowhere the first picture -/
def dark0 : Screen := fun i => (pictureAfter event F0 (given F0 files0) 80 0 (i / 320)).getD (i % 320) 0 + 1
theorem first_is_wrong : ¬ Claim prog := fun h => by
  refine first_wrong env0 able0 clear0 (s := dark0) (fun q => ?_) 1 (by decide) (h F0 P0 files0 c0 dark0 1 env0)
  have := q.1 0 0 (by decide +kernel) (by decide +kernel); unfold dark0 at this
  rw [show 0 * (4 * F0.step) + 0 = 0 by rw [Nat.zero_mul], show F0.w4 (F0.info + 4) = 80 by decide +kernel] at this
  exact plus_one _ this
end Asm
