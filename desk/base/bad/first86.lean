-- SPDX-License-Identifier: GPL-2.0-only
import Assumed86
import Wrong
/-! # The same base, as bytes on x86-64 -/
namespace Bytes
open Proven.Top X86K NanoMain Code Asm
set_option autoImplicit false
/-- **the claim is false of its bytes**: under all that `desk_right` assumes, with a firmware that is `Able` and answers, there is a run in which a picture is wrong -/
theorem first_wrong86 {F files ps src comp s} (A : Assumed F files ps src comp s) (able : F.Able) (ans : Answers F) : ¬ Claim86 F files s := fun q => by
  have E := env_of A
  let a : Asm.Screen := fun i => (pictureAfter event F (given F files) (F.w4 (F.info + 4)) 0 0).getD i 0 + 1
  have g := carry (begin_of A.fits A.made A.same A.entered).programs (first_does (s := a) E able) s (starts_at A) rfl
  obtain ⟨n, r, S, ⟨w', q1, al⟩, _⟩ := goes_there ans g (.inl rfl)
  have := (q a n r S).1; rw [al.seen, q1] at this
  have x := this.1 0 0 (Nat.lt_of_lt_of_le (by decide) A.setup.h80.1) (Nat.lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left 4 A.setup.w80.1))
  rw [Nat.zero_mul] at x; change (_ : UInt8) + 1 = _ at x
  exact plus_one _ x
end Bytes
