-- SPDX-License-Identifier: GPL-2.0-only
import OnX86
import End_step
import End_paint
import End_desk
/-! # The window manager on x86-64, with our three texts: nothing is left to assume of what they mean -/
namespace Bytes
open Proven.Top X86K NanoMain Code Asm
set_option autoImplicit false
/-- the texts of the three programs, byte for byte as in the files (`text_is` in ../x86.sh) -/
noncomputable def texts : Nat → List UInt8 | 0 => X86Step.NanoUser.nano.src | 1 => X86Paint.NanoUser.nano.src | _ => X86Loop.NanoUser.nano.src
/-- **they mean `step`, `paint` and `desk`** -/
theorem texts_meant (comp : Nat → Alloc.CompiledA) : Meant texts comp := fun k hk made x hx out => by
  match k, hk with
  | 0, _ => exact X86Step.means _ made x hx out
  | 1, _ => exact X86Paint.means _ made x hx out
  | 2, _ => exact X86Loop.means _ made x hx out
theorem assumed {F files ps comp s} (A : Assumed0 F files ps texts comp s) : Assumed F files ps texts comp s := ⟨A, texts_meant comp⟩
/-- **the window manager, on x86-64**: `desk_right` for the image with the code of these texts -/
theorem desk_on_x86 {F files ps comp s} (A : Assumed0 F files ps texts comp s) : Claim86 F files s := desk_right (assumed A)
/-- and it goes on -/
theorem desk_goes {F files ps comp s} (A : Assumed0 F files ps texts comp s) (able : F.Able) (a : Asm.Screen) (n : Nat) : Goes F (Right F files) (fun r => r.seen.length = n) ⟨s, a, []⟩ := desk_goes_on (assumed A) able a n
/-- texts that are exchanged do not mean this: `step` in the place of `paint` -/
theorem exchanged {comp : Nat → Alloc.CompiledA} (made : compileNanoX86 (SrcC.mk X86Step.NanoUser.nano.src) = some (comp 1)) {x : List UInt8} (hx : x.length ≤ 2 ^ 20) (o : (Step.m x).length ≤ 2 ^ 21 ∧ (Paint.m x).length ≤ 2 ^ 21) (ne : Step.m x ≠ Paint.m x) :
    ¬ Meant (fun k => if k = 1 then X86Step.NanoUser.nano.src else texts k) comp := fun h => by
  have a := h 1 (by decide) made x hx o.2; have b := X86Step.means _ made x hx o.1
  exact ne (Option.some.inj (b.symm.trans a))
end Bytes
