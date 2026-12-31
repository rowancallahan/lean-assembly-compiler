-- SPDX-License-Identifier: GPL-2.0-only
import Image
import Right
/-! # The window manager on x86-64: the bytes of the image, on Kraken's model of the processor -/
namespace Bytes
open Proven.Top X86K NanoMain Code Asm
set_option autoImplicit false
/-- **what the texts of the three programs mean**: for inputs of at most 1 MiB whose output is at most 2 MiB, what our Lean function says. This is `means`, which desk/x86.sh proves for each -/
def Meant (src : Nat → List UInt8) (comp : Nat → Alloc.CompiledA) : Prop :=
  ∀ k < 3, compileNanoX86 (SrcC.mk (src k)) = some (comp k) → ∀ x : List UInt8, x.length ≤ 2 ^ 20 → (Desk.program k x).length ≤ 2 ^ 21 → semOf (src k) (comp k) x = some (Desk.program k x)
/-- **all that is assumed, in one list.** `F`: the firmware; its answers are assumed in `Gate`, one for each call. `files`: fonts, pictures and texts, as desk/files.py puts them into the image; `ps`: the programs' code, from which `image` makes the bytes in the .efi; `src`: their texts; `s`: the processor and the memory when start/entry.S jumps to the first byte -/
structure Assumed (F : Firm) (files : List UInt8) (ps : List (List UInt8)) (src : Nat → List UInt8) (comp : Nat → Alloc.CompiledA) (s : X86KState) : Prop where
  /-- WaitForEvent is not at the address of another function -/
  apart : F.Apart
  /-- a time has 16 bytes -/
  ticks : ∀ k t, F.happens k = .tick (some t) → t.length = 16
  /-- all fits into the image; desk/base.py asserts it -/
  fits : Fits files ps
  /-- the files are as they must be, and the screen has a size that the programs take: 80 to 5000 pixels in a line, 80 to 65535 lines. Computed by desk/test/Table.lean -/
  setup : Desk.Setup (given F files) (F.w4 (F.info + 4)) F.high
  /-- a line of the screen is no longer than the step from line to line -/
  wide : F.w4 (F.info + 4) ≤ F.step
  /-- the code is what nano's compiler, as a function in Lean, makes of the texts: nano's compiled compiler has made it, which is only tested -/
  made : ∀ k < MANY, compileNanoX86 (SrcC.mk (src k)) = some (comp k)
  same : ∀ k (q : k < ps.length), ps[k] = (comp k).code
  meant : Meant src comp
  /-- start/entry.S -/
  entered : Entered F files ps s
theorem means_of {F files ps src comp s} (A : Assumed F files ps src comp s) : Means (progs src comp ps) := fun k hk x hx out => by
  show (if k < MANY then semOf (src k) (comp k) x else none) = _; rw [if_pos hk]; exact A.meant k hk (A.made k hk) x hx out
/-- what is to be seen at the waits: `Pictures`, for these files on this screen. That it can be false: `stale_is_wrong` -/
abbrev Right (F : Firm) (files : List UInt8) : List Asm.Screen → Prop := Pictures F (given F files) (F.w4 (F.info + 4))
theorem comes {F files ps src comp s} (A : Assumed F files ps src comp s) (a : Asm.Screen) (n : Nat) : Goes F (Right F files) (fun r => ∃ w', Comes' F (given F files) (F.w4 (F.info + 4)) n w' ∧ Alike s.code r w') ⟨s, a, []⟩ := by
  have B := begin_of A.fits A.made A.same A.entered
  have I : Is s prog (cpuOf s) := ⟨B.room, ⟨[], START, rfl, Int64.toBitVec_inj.1 (UInt64.toBitVec_inj.2 B.first)⟩, fun _ _ => rfl, rfl, fun a b h => by cases h⟩
  exact carry B.programs (machine_right (s := a) A.apart (means_of A) A.ticks A.fits.small B.handed A.setup A.wide n) s I rfl
/-- **The window manager, on x86-64.** The bytes are those of `image`, the processor is Kraken's model. From the first instruction of the base on, whatever keys and ticks come, whatever GetTime says or that it fails, after any number of steps: **each time that the machine has waited for a key or the clock, every byte of the picture of the state was on the screen; and it has touched no memory that is not its own, and has not faulted** -/
theorem desk_right {F files ps src comp s a n r} (A : Assumed F files ps src comp s) (S : Steps F n ⟨s, a, []⟩ r) : Right F files r.seen ∧ Alive F r := by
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
