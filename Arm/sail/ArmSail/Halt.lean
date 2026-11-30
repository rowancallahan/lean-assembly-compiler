/- Halting on `Proven.Top.armSail`: at a configured state whose PC is 4-aligned, in RAM and whose byte is absent from
the observed memory, the machine takes no step (`ArmProof.step_none`). DRAFT: not yet checked against the built model. -/
import ArmSail.Top
import Arm.Halt
namespace ArmSail
open Proven.Top ArmProof

theorem armSail_step_none {s : St} (hc : Proven.Top.armSail.configured s) {pc : UInt64}
    (hpc : (Proven.Top.armSail.observe s).programCounter = pc)
    (hr : 0x80000000 ≤ pc.toNat ∧ pc.toNat + 4 ≤ 0xC0000000) (hal : pc.toNat % 4 = 0)
    (h : (Proven.Top.armSail.observe s).memory pc = none) : Proven.Top.armSail.step s = none := by
  obtain ⟨hp, ⟨b, hb, hbr⟩, -, -, -, hsome⟩ := hc
  obtain ⟨p, hgp⟩ := Option.isSome_iff_exists.mp hsome
  have hpn : p.toNat = pc.toNat := by
    subst hpc; show p.toNat = (((s.regs.get? ._PC).map UInt64.ofBitVec).getD 0).toNat
    rw [hgp]; rfl
  have hn : s.mem.get? p.toNat = none := by
    rw [hpn]; simpa [armSail, armSailObserve] using h
  have hva : VaOK p.toNat := hpn ▸ vaRam (by omega) (by omega)
  obtain ⟨e, s', he⟩ := step_none ((pins_spec _).mp hp) p hgp hva (hpn ▸ hal) hn hb hbr
  show armSailStep s = none
  have : armSailStep s = stepS s := rfl
  rw [this]; simp [stepS, he]

end ArmSail
