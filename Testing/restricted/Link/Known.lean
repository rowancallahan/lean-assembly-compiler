/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The states of a call of `decide`, in the words the kernel's invariant uses. -/
import Link.Clocked
import Restricted.KernelPath

namespace Link
open LeanRV64D LeanRV64D.Functions Sail Box Restricted Restricted.Kernel

theorem clock_known {s t : St} (h : Known t) (mach : Mach s 0x0000000A00000000#64)
    (kept : Keeps s t) : ClockSteps.Known t := by
  obtain ⟨pc, w, here, hw, code, ready⟩ := h t ⟨⟨fun _ _ => rfl, fun _ c => c⟩, rfl, rfl, rfl⟩
  have plain : is_lpad_instruction (decodeW w) = false := by
    unfold decodeW
    simp only
    repeat' split
    all_goals rfl
  exact ⟨pc, w, decodeW w, _, here, mach_keeps mach kept, code, fun u h => decodes w hw u h,
    plain, .inl fun E _ t1 => ⟨E, ready E t1, t1⟩⟩

theorem decideKnown : DecideKnown image := by
  intro s u p h1 h2 mach h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 k inside j t lt way
  obtain ⟨k2, s2, path, each, ret, -⟩ :=
    nanoRuns s u p h1 h2 mach h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  by_cases before : j < k2
  · obtain ⟨-, kept, go⟩ := each j t (by omega) way
    obtain ⟨-, -, _, -, -, -, known⟩ := go before
    exact clock_known known mach kept
  · obtain ⟨c, hc, lo⟩ := inside k2 s2 (by omega) path
    have e : c = reg s 1 := Option.some.inj (hc.symm.trans ret.back)
    rw [e] at lo
    omega

end Link
