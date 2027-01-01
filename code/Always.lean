-- SPDX-License-Identifier: GPL-2.0-only
import Crossing
import March
/-! # The whole machine
`machine_never` (proofs/March.lean) asks that ring 3 keeps to its box (`Boxed`). That follows from `obeys` (Ring3.lean). What is left to believe: of the processor `Keeps` (Any.lean), whatever its instructions are; of around.S `MeansAny`. -/
set_option autoImplicit false
namespace Box.X64
variable {U X : Type _} {R : Processor U X}
theorem boxed {F : Sand.Firm} (k : Keeps R) (means : MeansAny F R) : Sand.Boxed F := fun j n hj m m9 q d y => by
  obtain ⟨x, k', p, q, w⟩ := means j hj _ _ q; exact obeys k hj (w d y)
/-- if the processes run only instructions of Kraken's, `Means` is enough -/
theorem boxed_kraken {F : Sand.Firm} {fetch : Fetch} (means : Means F fetch) : Sand.Boxed F := fun j n hj m m9 q d x => by
  obtain ⟨f, k, p, q, w⟩ := means j hj _ _ q; exact crossed_obeys hj (w d x)
/-- **from the first instruction of the base on**, over any number `n` of records, whatever code runs in ring 3, with whatever instructions: each block of each disk is as it was, or the disk itself allows to write it -/
theorem machine_always [P : Sand.Progs] [B : Sand.Boots] {c : Asm.Cpu} (add : c.reg 12 = B.add) (boot : c.reg 6 = B.boot) (gate : c.reg 14 = B.gate) (system : c.reg 13 = B.system) (copy : c.reg 7 = B.copy)
    (name : Base.slice c.mem Sand.Code.BLOCKS 16 = Sand.BLOCK_GUID) (tab : ∀ (k : Nat), k < 6 → Asm.ld8 c.mem (Sand.Code.TABLE + 8 * k) = P.at' k) (keeps : Keeps R) (means : MeansAny Sand.Boots.firm R) (d : Sand.Disks) (n : Nat) :
    Sand.Begins (fun l c' => (Sand.Over l c') ∨ ((l = Sand.behind Sand.Code.loop) ∧ (Sand.Safe (Sand.Kept d) n d l c'))) Sand.prog c :=
  Sand.machine_never add boot gate system copy name tab (boxed keeps means) d n
/-- **the first promise**: the same, and from the moment at which rights are typed up to the next prompt only the blocks change that these rights allow to write (`Sand.Rule`) -/
theorem machine_typed9 [P : Sand.Progs] [B : Sand.Boots] {c : Asm.Cpu} (add : c.reg 12 = B.add) (boot : c.reg 6 = B.boot) (gate : c.reg 14 = B.gate) (system : c.reg 13 = B.system) (copy : c.reg 7 = B.copy)
    (name : Base.slice c.mem Sand.Code.BLOCKS 16 = Sand.BLOCK_GUID) (tab : ∀ (k : Nat), k < 6 → Asm.ld8 c.mem (Sand.Code.TABLE + 8 * k) = P.at' k) (keeps : Keeps R) (means : MeansAny Sand.Boots.firm R) (d : Sand.Disks) (n : Nat) :
    Sand.Begins (fun l c' => (Sand.Over l c') ∨ ((l = Sand.behind Sand.Code.loop) ∧ (∃ (s : _root_.Sys.State), (_root_.Sys.Start s) ∧ (s.disk = d) ∧ (Sand.Rule s d c') ∧ (Sand.Each s n d l c')))) Sand.prog c :=
  Sand.machine_typed add boot gate system copy name tab (boxed keeps means) d n
end Box.X64
