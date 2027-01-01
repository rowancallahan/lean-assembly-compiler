/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The premises of `Link.nanoDoes` can all be met: a state after a boot, at `decide`, as the kernel
calls it. So the theorem gives a real run of `decide` in the Sail model. -/
import Link.Refute
import Link.NanoDoes

set_option maxRecDepth 1000000

namespace Link
open LeanRV64D LeanRV64D.Functions Sail Box Restricted Restricted.Kernel
open Restricted.Kernel (pc reg)

/-- `bad` with `pmpaddr_n` back and the kernel's return address -/
def goodRegs (m : Proven.Regs) : Proven.Regs :=
  let m := m.insert .pmpaddr_n (Vector.replicate 64 0#64)
  m.insert .x1 0x800000bc#64

def good (program : List UInt8) : St := { bad program with regs := goodRegs (bad program).regs }

theorem get_good (program : List UInt8) (r : Register) (h1 : r ≠ .pmpaddr_n) (h2 : r ≠ .x1) :
    (good program).regs.get? r = (bad program).regs.get? r := by
  simp [good, goodRegs, Std.ExtDHashMap.get?_insert, Ne.symm h1, Ne.symm h2]

theorem mach_good (program : List UInt8) : Mach (good program) 0x0000000A00000000#64 := by
  have h := mach_bad program
  have keep : ∀ r, r ≠ Register.pmpaddr_n → r ≠ .x1 →
      (good program).regs.get? r = (bad program).regs.get? r := get_good program
  refine ⟨(keep _ (by decide) (by decide)).trans h.priv, (keep _ (by decide) (by decide)).trans h.hart,
    (keep _ (by decide) (by decide)).trans h.misa, (keep _ (by decide) (by decide)).trans h.mstatus,
    h.mie0, h.mprv, h.sxl, (keep _ (by decide) (by decide)).trans h.mcountinhibit,
    (keep _ (by decide) (by decide)).trans h.minstretcfg,
    still (keep _ (by decide) (by decide)) h.minstret, still (keep _ (by decide) (by decide)) h.mideleg,
    still (keep _ (by decide) (by decide)) h.mip, still (keep _ (by decide) (by decide)) h.mie,
    still (keep _ (by decide) (by decide)) h.sig_meip, still (keep _ (by decide) (by decide)) h.sig_seip,
    (keep _ (by decide) (by decide)).trans h.elp, (keep _ (by decide) (by decide)).trans h.mseccfg,
    (keep _ (by decide) (by decide)).trans h.htif, (keep _ (by decide) (by decide)).trans h.pma, ?_⟩
  intro r hr
  have := h.xs r hr
  simp [good, goodRegs, Std.ExtDHashMap.contains_insert, this]

/-- a state, rights and program that meet every premise of `NanoDoes image` -/
theorem premises_met {G : Prop} (use : ∀ (s : St) (u : Setup) (p : List UInt64), p.length = 50 →
    u.read.length + u.write.length ≤ 2 → Mach s 0x0000000A00000000#64 →
    Present s image.work.toNat image.workTop.toNat →
    Present s image.outbuf.toNat (image.outbuf.toNat + 64) →
    (Kernel.reg s 1).toNat < image.inbuf.toNat →
    0x80000000 ≤ (Kernel.reg s 1).toNat → (Kernel.reg s 1).toNat + 4 ≤ image.decide.toNat →
    (∃ c, s.regs.get? .pmpcfg_n = some c ∧ ∀ i < 64, c[i]! = 0#8) →
    (∃ a, s.regs.get? .pmpaddr_n = some a) → (∀ c ∈ image.code, s.mem[c.1]? = some c.2) →
    Kernel.pc s = some image.decide → Kernel.reg s 10 = image.inbuf →
    (Kernel.reg s 11).toNat = (encode u p).length → Kernel.reg s 12 = image.work →
    Kernel.reg s 13 = image.outbuf → Kernel.reg s 2 = image.workTop → (Kernel.reg s 1).toNat % 4 = 0 →
    Holds s image.inbuf.toNat (encode u p) →
    Kernel.reg s 1 = 0x800000bc#64 → image.decide = at_decide → G) : G := by
  let program : List UInt8 := List.replicate winSize 0
  have len : program.length = winSize := List.length_replicate
  have boot := (boot_witness program len).2
  have img : image.inbuf = 0x80100000#64 ∧ image.work = 0x81000000#64 ∧
      image.workTop = 0x82000000#64 ∧ image.outbuf = 0x801001e0#64 ∧
      image.decide = at_decide := by decide +kernel
  have m := mach_good program
  have r1 : Kernel.reg (good program) 1 = 0x800000bc#64 := by
    simp [Kernel.reg, Proven.xval, good, goodRegs, bad, badRegs, Std.ExtDHashMap.get?_insert]
  have r2 : Kernel.reg (good program) 2 = 0x82000000#64 := by
    simp [Kernel.reg, Proven.xval, good, goodRegs, bad, badRegs, Std.ExtDHashMap.get?_insert]
  have r10 : Kernel.reg (good program) 10 = at_inbuf := by
    simp [Kernel.reg, Proven.xval, good, goodRegs, bad, badRegs, Std.ExtDHashMap.get?_insert]
  have r11 : Kernel.reg (good program) 11 = 472#64 := by
    simp [Kernel.reg, Proven.xval, good, goodRegs, bad, badRegs, Std.ExtDHashMap.get?_insert]
  have r12 : Kernel.reg (good program) 12 = 0x81000000#64 := by
    simp [Kernel.reg, Proven.xval, good, goodRegs, bad, badRegs, Std.ExtDHashMap.get?_insert]
  have r13 : Kernel.reg (good program) 13 = at_outbuf := by
    simp [Kernel.reg, Proven.xval, good, goodRegs, bad, badRegs, Std.ExtDHashMap.get?_insert]
  have pcs : pc (good program) = some at_decide := by
    refine (get_good program _ (by decide) (by decide)).trans ?_
    simp [bad, badRegs, Std.ExtDHashMap.get?_insert]
  have present : ∀ lo hi : Nat, 0x80000000 ≤ lo → hi ≤ 0x82000000 → Present (good program) lo hi :=
    fun lo hi a b j j1 j2 => boot.ram j (by omega) (by omega)
  have cfg : ∃ c, (good program).regs.get? .pmpcfg_n = some c ∧ ∀ i < 64, c[i]! = 0#8 :=
    ⟨_, (get_good program _ (by decide) (by decide)).trans
      ((get_bad program _ (by decide)).trans (boot_rep program).1.cfg), start_witness.off⟩
  have paddr : ∃ a, (good program).regs.get? .pmpaddr_n = some a :=
    ⟨Vector.replicate 64 0#64, by simp [good, goodRegs, Std.ExtDHashMap.get?_insert]⟩
  have size : (encode { kernelSetup with blocks := 0 } regs0).length = 472 := by decide +kernel
  exact use (good program) { kernelSetup with blocks := 0 } regs0
    (by decide) (by decide) m
    (by rw [img.2.1, img.2.2.1]; exact present _ _ (by decide) (by decide))
    (by rw [img.2.2.2.1]; exact present _ _ (by decide) (by decide))
    (by rw [r1, img.1]; decide) (by rw [r1]; decide) (by rw [r1, img.2.2.2.2]; decide) cfg paddr
    boot.code (by rw [img.2.2.2.2]; exact pcs)
    (by rw [r10, img.1]; rfl) (by rw [r11, size]; rfl)
    (by rw [r12, img.2.1])
    (by rw [r13, img.2.2.2.1]; rfl)
    (by rw [r2, img.2.2.1]) (by rw [r1]; decide)
    (by rw [img.1]; exact boot.input) r1 img.2.2.2.2

theorem nanoDoes_not_empty : ∃ (s s' : St) (k : Nat), 0 < k ∧ Steps k s s' ∧ pc s = some at_decide ∧
    pc s' = some 0x800000bc#64 ∧ reg s' 11 = 24 := by
  refine premises_met fun s u p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 r1 d => ?_
  obtain ⟨k, s', path, -, ret, -, a1, -⟩ :=
    nanoDoes s u p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have pcs : pc s = some at_decide := d ▸ h12
  have back := ret.back
  rw [r1] at back
  refine ⟨_, s', k, ?_, path, pcs, back, a1⟩
  cases path with
  | nil =>
    rw [pcs] at back
    exact absurd (Option.some.inj back) (by decide)
  | cons _ _ => omega

end Link

#print axioms Link.nanoDoes
#print axioms Link.nanoDoes_not_empty
