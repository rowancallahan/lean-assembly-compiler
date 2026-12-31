-- SPDX-License-Identifier: GPL-2.0-only
import Assumed86
import Wrong
/-! # The same base, as bytes on x86-64 -/
namespace Bytes
open Proven.Top X86K NanoMain Code Asm
set_option autoImplicit false
/-- **the claim is false of its bytes**: under all that `desk_right` assumes, with a firmware that is `Able` and answers, if the first wait ends with a tick after which another line belongs on the screen, there is a run in which a picture is wrong: the second one -/
theorem late_wrong86 {F files ps src comp s} (A : Assumed F files ps src comp s) (able : F.Able) (ans : Answers F)
    (other : ∃ Y < F.high, pictureAfter made F (given F files) (F.w4 (F.info + 4)) 1 Y ≠ pictureAfter event F (given F files) (F.w4 (F.info + 4)) 1 Y) : ¬ Claim86 F files s := fun q => by
  have g := carry (begin_of A.fits A.made A.same A.entered).programs (machine_does (s := fun _ => 0) (env_of A) 2) s (starts_at A) rfl
  obtain ⟨n, r, S, ⟨w', q1, al⟩, g1⟩ := goes_there ans g trivial
  have g2 := (q _ n r S).1; rw [al.seen] at g1 g2
  rcases q1 with ⟨_, l, _⟩ | ⟨_, ne⟩
  · exact two_differ other l g1 g2
  · exact ne able
end Bytes
