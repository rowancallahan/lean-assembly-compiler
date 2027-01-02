/- Kraken-bound: Kraken's `load` and `store` go through lists of bytes since its commit for Lean 4.37.  Here: they are what they were
in the version before (120924f9), at every address that is in the data memory or not. -/
import X86K.Step
set_option autoImplicit false
namespace X86K
open Proven.Top
open Kraken (Labels require_access)
open Kraken.X64 hiding MachineState

theorem load_eq (s : MachineData) (a : BitVec 64) (w : Width) (ret : w.type → MachineData → Effects) :
    s.load a w ret = require_access require_read_access a (UInt64.ofNat w.bytes) fun _ =>
      match Mem.loadInt s.dmem a w.bytes with
      | some i => ret (.ofInt _ i) s
      | none => nonmem_load s.dmem a w.bytes fun bs dmem => ret (.ofBytes _ bs) { s with dmem } := by
  unfold MachineData.load MachineData.loadBytes Kraken.Effects.loadBytes Mem.loadInt
  congr 1; funext _
  cases Mem.loadBytes s.dmem a w.bytes <;> rfl

theorem store_eq (s : MachineData) (a : BitVec 64) {w : Width} (x : w.type) (ret : MachineData → Effects) :
    s.store a x ret = require_access require_write_access a (UInt64.ofNat w.bytes) fun _ =>
      match Mem.loadInt s.dmem a w.bytes with
      | some _ => ret { s with dmem := Mem.storeInt s.dmem a w.bytes x.toInt }
      | none => nonmem_store s.dmem a (x.toBytes w.bytes) fun dmem => ret { s with dmem } := by
  have hl : (x.toBytes w.bytes).length = w.bytes := Int.toBytes_length _ _
  unfold MachineData.store MachineData.storeBytes Kraken.Effects.storeBytes Mem.loadInt
  rw [hl]
  congr 1; funext _
  cases Mem.loadBytes s.dmem a w.bytes <;> rfl

/-- the number of set bits as the version before counted it (its `cpopNatRec_`, word for word); the parity flag uses it -/
def countBefore {w} (x : BitVec w) (pos acc : Nat) : Nat :=
  match pos with
  | 0 => acc
  | n + 1 => countBefore x n (acc + (x.getLsbD n).toNat)

theorem cpop_eq {w} (x : BitVec w) : BitVec.ofNat w (countBefore x w 0) = x.cpop := by
  have h : ∀ n acc, countBefore x n acc = BitVec.cpopNatRec x n acc := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro acc; simp only [countBefore, BitVec.cpopNatRec]; exact ih _
  simp only [BitVec.cpop, h]

/-! The machine is strict: an access that is not wholly in the data memory has no successor.  The compiler's proofs follow runs that go
well, so none of them would notice if the machine let such an access pass; these two do. -/

theorem access_resolve (o : Nat → UInt64) (r : Std.Rco (Fin (UInt64.size + 1)) → (Unit → Effects) → Effects) (a : BitVec 64) (n : UInt64)
    (ok : Unit → Effects) (t : Nat) (h : ∀ p k, x86Resolve o (r p k) t = x86Resolve o (k ()) t) :
    x86Resolve o (require_access r a n ok) t = x86Resolve o (ok ()) t := by
  unfold require_access; dsimp only; split <;> simp only [h]

theorem load_outside (o : Nat → UInt64) (t : Nat) (s : MachineData) (a : BitVec 64) (w : Width) (ret : w.type → MachineData → Effects)
    (h : Mem.loadInt s.dmem a w.bytes = none) : x86Resolve o (s.load a w ret) t = none := by
  rw [load_eq, access_resolve o require_read_access _ _ _ _ fun _ _ => rfl, h]; rfl

theorem store_outside (o : Nat → UInt64) (t : Nat) (s : MachineData) (a : BitVec 64) {w : Width} (x : w.type) (ret : MachineData → Effects)
    (h : Mem.loadInt s.dmem a w.bytes = none) : x86Resolve o (s.store a x ret) t = none := by
  rw [store_eq, access_resolve o require_write_access _ _ _ _ fun _ _ => rfl, h]; rfl

end X86K
