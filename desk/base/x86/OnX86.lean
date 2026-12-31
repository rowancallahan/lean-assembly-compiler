-- SPDX-License-Identifier: GPL-2.0-only
import Assumed86
import Right
/-! # The window manager on x86-64: the claim is true of the bytes of our image. For two images with a mistake in the base it is false: ../bad -/
namespace Bytes
open Proven.Top X86K NanoMain Code Asm
set_option autoImplicit false
theorem comes {F files ps src comp s} (A : Assumed F files ps src comp s) (a : Asm.Screen) (n : Nat) : Goes F (Right F files) (fun r => ∃ w', Comes' event F (given F files) (F.w4 (F.info + 4)) n w' ∧ Alike s.code r w') ⟨s, a, []⟩ := by
  exact carry (begin_of A.fits A.made A.same A.entered).programs (machine_right F _ files _ a n (env_of A)) s (starts_at A) rfl
/-- **The window manager, on x86-64.** The bytes are those of `image`, the processor is Kraken's model. From the first instruction of the base on, whatever keys and ticks come, whatever GetTime says or that it fails, after any number of steps: **each time that the machine has waited for a key or the clock, every byte of the picture of the state was on the screen; and it has touched no memory that is not its own, and has not faulted** -/
theorem desk_right {F files ps src comp s} (A : Assumed F files ps src comp s) : Claim86 F files s := fun a n r S => by
  have nc := (begin_of A.fits A.made A.same A.entered).gate
  rcases (comes A a (n + 1)).steps nc rfl trivial S with q | ⟨m, r1, hm, ⟨w', q, al⟩, S', _, g⟩
  · exact q
  · rcases q with ⟨_, l, _⟩ | ⟨d, _⟩
    · -- so many waits need as many steps
      have most : ∀ {n a b}, Steps F n a b → b.seen.length ≤ a.seen.length + n := by
        intro n a b S; induction S with
        | none => exact Nat.le_refl _
        | more x _ ih => cases x with
          | instr => have ih' := ih; dsimp only at ih' ⊢; omega
          | @gate s0 a0 t0 _ _ _ _ => dsimp only at ih ⊢; have : (if waits F s0 then a0 :: t0 else t0).length ≤ t0.length + 1 := (by split; exact Nat.le_refl _; exact Nat.le_succ _); omega
      have h1 := most S; have h2 := S'.seen; rw [al.seen, l] at h2; exact absurd h1 (by show ¬ r.seen.length ≤ 0 + n; omega)
    · have i := al.is; rw [d] at i; exact from_rest nc m r1 r _ i al.code g S'
/-- **It goes on**: with a firmware that is `Able` the machine comes to its `n`-th wait and behind it, for each `n`, after finitely many steps, whatever the firmware answers as `Gate` allows -/
theorem desk_goes_on {F files ps src comp s} (A : Assumed F files ps src comp s) (able : F.Able) (a : Asm.Screen) (n : Nat) : Goes F (Right F files) (fun r => r.seen.length = n) ⟨s, a, []⟩ :=
  (comes A a n).but fun r ⟨w', q, al⟩ => by rcases q with ⟨_, l, _⟩ | ⟨_, no⟩; rw [al.seen]; exact l; exact absurd able no
end Bytes
