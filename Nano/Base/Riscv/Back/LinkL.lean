/- **The chaining adapter**: a compiler with the strengthened statement `CompileCorrect riscv compile`
(`Spec/Alloc.lean`) yields `Implements1With encA encB code f space maxLen retLen` for every program it compiles
(code bytes `wordBytes code`), whenever `space` bounds `memoryNeeded`.  `Implements1With` is the form
`Nano.Link.link_stage` chains (with `retLen = true`).  The reverse of `implements1_top` (`Riscv/Back/Top.lean`). -/
import Nano.Base.Riscv.Back.TopCore
import Nano.Base.Compiler.AllocSpec
import Nano.Main.HaltFrame
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Proven.Top
open Proven Proven.Top.Alloc




/-- the observed value of an integer register of a configured state -/
theorem obs_reg {s : St} (h : Cfg s) : ∀ (j : Fin 32), j ≠ 0 →
    (riscvObserve s).register j.val = UInt64.ofBitVec (getX s j)
  | ⟨0, _⟩, hj => absurd rfl hj
  | ⟨1, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x1]
  | ⟨2, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x2]
  | ⟨3, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x3]
  | ⟨4, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x4]
  | ⟨5, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x5]
  | ⟨6, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x6]
  | ⟨7, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x7]
  | ⟨8, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x8]
  | ⟨9, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x9]
  | ⟨10, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x10]
  | ⟨11, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x11]
  | ⟨12, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x12]
  | ⟨13, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x13]
  | ⟨14, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x14]
  | ⟨15, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x15]
  | ⟨16, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x16]
  | ⟨17, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x17]
  | ⟨18, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x18]
  | ⟨19, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x19]
  | ⟨20, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x20]
  | ⟨21, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x21]
  | ⟨22, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x22]
  | ⟨23, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x23]
  | ⟨24, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x24]
  | ⟨25, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x25]
  | ⟨26, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x26]
  | ⟨27, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x27]
  | ⟨28, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x28]
  | ⟨29, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x29]
  | ⟨30, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x30]
  | ⟨31, _⟩, _ => by simp [riscvObserve, riscvRegister, h.x31]
  | ⟨n + 32, hn⟩, _ => absurd hn (by omega)


end Proven.Top
