/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `Cfg`, `Mach` and `Boot` on the full processor say what they said before they took a set of
`misa` values. `OldCfg` and `OldMach` are the earlier definitions, copied. -/
import Link.Step
import Spec.Riscv
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace SameMeaning

section
open Proven

structure OldCfg (s : St) : Prop where
  priv : s.regs.get? .cur_privilege = some .Machine
  hart : s.regs.get? .hart_state = some (.HART_ACTIVE ())
  misa : s.regs.get? .misa = some 0x800000000014112F#64
  mstatus : s.regs.get? .mstatus = some 0x0000000A00000000#64
  mcountinhibit : s.regs.get? .mcountinhibit = some 0#32
  minstretcfg : s.regs.get? .minstretcfg = some 0#64
  pmpcfg : s.regs.get? .pmpcfg_n = some (Vector.replicate 64 0#8)
  htif : s.regs.get? .htif_tohost_base = some none
  elp : s.regs.get? .elp = some 0#1
  mseccfg : s.regs.get? .mseccfg = some 0#64
  pma : ∃ a b, s.regs.get? .pma_regions = some [⟨0x80000000#64, 0x80000000#64, a, b⟩] ∧
    a.executable ∧ a.readable ∧ a.writable
  present : ∀ r ∈ [Register.mideleg, .mip, .mie, .sig_meip, .sig_seip, .pmpaddr_n, .minstret, .PC,
    .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
    .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31],
    s.regs.contains r

theorem cfg_iff (s : St) : Proven.Cfg s ↔ OldCfg s := by
  constructor
  · intro h
    have full : s.regs.get? .misa = some 0x800000000014112F#64 := by
      obtain ⟨v, e, rfl⟩ := h.misa
      exact e
    exact ⟨h.priv, h.hart, full, h.mstatus, h.mcountinhibit, h.minstretcfg, h.pmpcfg, h.htif, h.elp, h.mseccfg, h.pma, h.present⟩
  · intro h
    exact ⟨h.priv, h.hart, ⟨_, h.misa, rfl⟩, h.mstatus, h.mcountinhibit, h.minstretcfg, h.pmpcfg, h.htif, h.elp, h.mseccfg, h.pma, h.present⟩

end

section
open Restricted Restricted.Kernel

structure OldMach (s : St) (m : BitVec 64) : Prop where
  priv : s.regs.get? .cur_privilege = some .Machine
  hart : s.regs.get? .hart_state = some (.HART_ACTIVE ())
  misa : s.regs.get? .misa = some 0x800000000014112F#64
  mstatus : s.regs.get? .mstatus = some m
  mie0 : _get_Mstatus_MIE m = 0#1
  mprv : _get_Mstatus_MPRV m = 0#1
  sxl : _get_Mstatus_SXL m = 2#2
  mcountinhibit : s.regs.get? .mcountinhibit = some 0#32
  minstretcfg : s.regs.get? .minstretcfg = some 0#64
  minstret : ∃ v, s.regs.get? .minstret = some v
  mideleg : ∃ v, s.regs.get? .mideleg = some v
  mip : ∃ v, s.regs.get? .mip = some v
  mie : ∃ v, s.regs.get? .mie = some v
  sig_meip : ∃ v, s.regs.get? .sig_meip = some v
  sig_seip : ∃ v, s.regs.get? .sig_seip = some v
  elp : s.regs.get? .elp = some 0#1
  mseccfg : s.regs.get? .mseccfg = some 0#64
  htif : s.regs.get? .htif_tohost_base = some none
  pma : s.regs.get? .pma_regions = some [ram]
  xs : Proven.xpresent s.regs

/-- `Mach` now asks less of `misa`; with the full value it is what it was -/
theorem mach_iff (s : St) (m : BitVec 64) :
    (Mach s m ∧ s.regs.get? .misa = some 0x800000000014112F#64) ↔ OldMach s m := by
  constructor
  · intro ⟨h, full⟩
    exact ⟨h.priv, h.hart, full, h.mstatus, h.mie0, h.mprv, h.sxl, h.mcountinhibit, h.minstretcfg, h.minstret, h.mideleg, h.mip, h.mie, h.sig_meip, h.sig_seip, h.elp, h.mseccfg, h.htif, h.pma, h.xs⟩
  · intro h
    refine ⟨⟨h.priv, h.hart, ⟨_, h.misa, by unfold MisaOk; decide⟩, h.mstatus, h.mie0, h.mprv, h.sxl, h.mcountinhibit, h.minstretcfg, h.minstret, h.mideleg, h.mip, h.mie, h.sig_meip, h.sig_seip, h.elp, h.mseccfg, h.htif, h.pma, h.xs⟩, h.misa⟩

/-- `Boot` is: a start with C, M, S, U, and the full `misa`. Everything else in it is unchanged
text, and `Rep` differs only in `Mach` (above). -/
theorem boot_iff (I : Image) (u : Box.Setup) (program : List UInt8) (x : Mc) :
    Boot I u program x ↔
      BootFor MisaOk I u program x ∧ x.s.regs.get? .misa = some 0x800000000014112F#64 := by
  constructor
  · intro b
    refine ⟨b.ok, ?_⟩
    obtain ⟨v, e, rfl⟩ := b.misa
    exact e
  · intro ⟨b, full⟩
    exact { b with misa := ⟨_, full, rfl⟩ }

end

end SameMeaning

#print axioms SameMeaning.cfg_iff
#print axioms SameMeaning.mach_iff
#print axioms SameMeaning.boot_iff
