-- SPDX-License-Identifier: GPL-2.0-only
import Image
import Claim
/-! # What is assumed of the window manager on x86-64, and what is claimed: of the bytes of the image, on Kraken's model of the processor -/
namespace Bytes
open Proven.Top X86K NanoMain Code Asm
set_option autoImplicit false
/-- **what the texts of the three programs mean**: for inputs of at most 1 MiB whose output is at most 2 MiB, what our Lean function says. This is `means`, which ../../x86.sh proves for each -/
def Meant (src : Nat → List UInt8) (comp : Nat → Alloc.CompiledA) : Prop :=
  ∀ k < 3, compileNanoX86 (SrcC.mk (src k)) = some (comp k) → ∀ x : List UInt8, x.length ≤ 2 ^ 20 → (Desk.program k x).length ≤ 2 ^ 21 → semOf (src k) (comp k) x = some (Desk.program k x)
/-- **all that is assumed, in one list.** `F`: the firmware; its answers are assumed in `Gate`, one for each call. `files`: fonts, pictures and texts, as desk/files.py puts them into the image; `ps`: the programs' code, from which `image` makes the bytes in the .efi; `src`: their texts; `s`: the processor and the memory when start/entry.S jumps to the first byte -/
structure Assumed0 (F : Firm) (files : List UInt8) (ps : List (List UInt8)) (src : Nat → List UInt8) (comp : Nat → Alloc.CompiledA) (s : X86KState) : Prop where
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
  /-- start/entry.S -/
  entered : Entered F files ps s
/-- the same, and what the texts mean. For our three texts that is proved: ../../join/Joined.lean -/
structure Assumed (F : Firm) (files : List UInt8) (ps : List (List UInt8)) (src : Nat → List UInt8) (comp : Nat → Alloc.CompiledA) (s : X86KState) : Prop extends Assumed0 F files ps src comp s where
  meant : Meant src comp
theorem means_of {F files ps src comp s} (A : Assumed F files ps src comp s) : Means (progs src comp ps) := fun k hk x hx out => by
  show (if k < MANY then semOf (src k) (comp k) x else none) = _; rw [if_pos hk]; exact A.meant k hk (A.made k hk) x hx out
/-- what is to be seen at the waits: `Pictures`, for these files on this screen. That it can be false: `stale_is_wrong` -/
abbrev Right (F : Firm) (files : List UInt8) : List Asm.Screen → Prop := Pictures event F (given F files) (F.w4 (F.info + 4))
/-- the assumptions of the abstract machine follow -/
theorem env_of {F files ps src comp s} (A : Assumed F files ps src comp s) : Env F (progs src comp ps) files (cpuOf s) :=
  ⟨A.apart, means_of A, A.ticks, A.fits.small, (begin_of A.fits A.made A.same A.entered).handed, A.setup, A.wide⟩
theorem starts_at {F files ps src comp s} (A : Assumed F files ps src comp s) : Is s prog (cpuOf s) :=
  have B := begin_of A.fits A.made A.same A.entered
  ⟨B.room, ⟨[], START, rfl, Int64.toBitVec_inj.1 (UInt64.toBitVec_inj.2 B.first)⟩, fun _ _ => rfl, rfl, fun a b h => by cases h⟩
/-- **what is claimed of the machine code in the memory of `s`**: after any number of steps, whatever keys and ticks come, whatever GetTime says or that it fails: each time that the machine has waited for a key or the clock, every byte of the picture of the state was on the screen; and it has touched no memory that is not its own, and has not faulted -/
def Claim86 (F : Firm) (files : List UInt8) (s : X86KState) : Prop := ∀ (a : Asm.Screen) (n : Nat) (r : Real), Steps F n ⟨s, a, []⟩ r → Right F files r.seen ∧ Alive F r
/-! ## Can it fail? -/
/-- the firmware has an answer to everything that the base may ask. Nothing in `desk_right` needs it; but without it a run could be over before the first wait -/
def Answers (F : Firm) : Prop := ∀ (s : X86KState) (a : Asm.Screen) (t : List Asm.Screen), UInt64.ofBitVec s.core.pc.toBitVec = F.gate → Asks F (cpuOf s) → ∃ s' a', Gate F s a t s' a'
/-- then there is a run to the end that `Goes` speaks of -/
theorem goes_there {F Good Q r} (ans : Answers F) (g : Goes F Good Q r) : Good r.seen → ∃ n r', Steps F n r r' ∧ (Q r' ∧ Good r'.seen) := by
  induction g with
  | here q => exact fun h => ⟨0, _, .none, q, h⟩
  | instr e _ ih => intro h; obtain ⟨n, r', S, q⟩ := ih h; exact ⟨n + 1, r', .more (.instr e) S, q⟩
  | @gate s a t e good q _ ih =>
    intro h; obtain ⟨s', a', G⟩ := ans s a t e q
    obtain ⟨n, r', S, q⟩ := ih s' a' G (by dsimp only at h ⊢; split; exact good ‹_›; exact h); exact ⟨n + 1, r', .more (.gate e G) S, q⟩
end Bytes
