/- `StartCorrect` can be met on the RISC-V machine (StartExists.lean), and the machine is strict: it takes a step exactly where the
Sail model retires an instruction (`Retires`, Spec/Riscv.lean), so a trap is no step. -/
import Nano.Main.StartExists
import Spec.RiscvMachine
set_option autoImplicit false
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1
namespace Proven.Top.Start

abbrev Bytes := Std.ExtHashMap Nat (BitVec 8)

/-- write `bs` at `a, a+1, ...` -/
def load : Bytes → Nat → List UInt8 → Bytes
  | m, _, [] => m
  | m, a, b :: bs => load (m.insert a b.toBitVec) (a + 1) bs

theorem load_get : ∀ (bs : List UInt8) (m : Bytes) (a k : Nat),
    (load m a bs)[k]? = if a ≤ k ∧ k < a + bs.length then bs[k - a]?.map UInt8.toBitVec else m[k]? := by
  intro bs
  induction bs with
  | nil => intro m a k; simp [load]; omega
  | cons b bs ih =>
    intro m a k
    rw [load, ih, Std.ExtHashMap.getElem?_insert]
    by_cases h1 : a + 1 ≤ k ∧ k < a + 1 + bs.length
    · rw [ite_eq_left h1, ite_eq_left (by simp; omega)]
      obtain ⟨j, rfl⟩ : ∃ j, k = a + 1 + j := ⟨k - (a + 1), by omega⟩
      simp [show a + 1 + j - a = j + 1 by omega]
    · rw [ite_eq_right h1]
      by_cases h2 : a = k
      · subst h2; simp
      · rw [ite_eq_right (by simpa using h2), ite_eq_right (by simp; omega)]

/-- RAM may be executed, read and written -/
def ram : PMA := { (default : PMA) with executable := true, readable := true, writable := true }

/-- Sail's values after a reset, and the registers of a call -/
def regs (pc : BitVec 64) (c : Call) : Std.ExtDHashMap Register RegisterType :=
  ((∅ : Std.ExtDHashMap Register RegisterType)
  |>.insert .cur_privilege .Machine
  |>.insert .hart_state (.HART_ACTIVE ())
  |>.insert .misa 0x800000000014112F#64
  |>.insert .mstatus 0x0000000A00000000#64
  |>.insert .mcountinhibit 0#32
  |>.insert .minstretcfg 0#64
  |>.insert .pmpcfg_n (Vector.replicate 64 0#8)
  |>.insert .htif_tohost_base none
  |>.insert .elp 0#1
  |>.insert .mseccfg 0#64
  |>.insert .pma_regions [⟨0x80000000#64, 0x80000000#64, ram, false⟩]
  |>.insert .mideleg 0#64 |>.insert .mip 0#64 |>.insert .mie 0#64 |>.insert .sig_meip 0#1 |>.insert .sig_seip 0#1
  |>.insert .pmpaddr_n (Vector.replicate 64 0#64)
  |>.insert .minstret 0#64
  |>.insert .PC pc
  |>.insert .x1 c.returnAddress.toBitVec |>.insert .x2 (c.workAddress + c.workLength.toUInt64).toBitVec
  |>.insert .x3 0#64 |>.insert .x4 0#64 |>.insert .x5 0#64 |>.insert .x6 0#64 |>.insert .x7 0#64 |>.insert .x8 0#64 |>.insert .x9 0#64
  |>.insert .x10 c.inputAddress.toBitVec |>.insert .x11 c.inputLength.toUInt64.toBitVec |>.insert .x12 c.workAddress.toBitVec
  |>.insert .x13 c.outputAddress.toBitVec |>.insert .x14 c.outputLength.toUInt64.toBitVec
  |>.insert .x15 0#64 |>.insert .x16 0#64 |>.insert .x17 0#64 |>.insert .x18 0#64 |>.insert .x19 0#64 |>.insert .x20 0#64
  |>.insert .x21 0#64 |>.insert .x22 0#64 |>.insert .x23 0#64 |>.insert .x24 0#64 |>.insert .x25 0#64 |>.insert .x26 0#64
  |>.insert .x27 0#64 |>.insert .x28 0#64 |>.insert .x29 0#64 |>.insert .x30 0#64 |>.insert .x31 0#64)

def rvState (code input : List UInt8) (out work : Nat) : St :=
  { regs := regs 0x80000000#64 (call 0x80000000 code input out work), choiceState := (),
    mem := load ∅ 0x80000000 (image code input out work), tags := (), cycleCount := 0, sailOutput := #[] }

theorem rv_cfg (code input : List UInt8) (out work : Nat) : Cfg (rvState code input out work) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨ram, false, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [rvState, regs, ram, Std.ExtDHashMap.get?_insert, Std.ExtDHashMap.contains_insert] <;> rfl

theorem rv_shows (code input : List UInt8) (out work : Nat) :
    Shows riscv (rvState code input out work) 0x80000000 code input out work := by
  refine ⟨rv_cfg .., ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    intro a
    show ((load ∅ 0x80000000 (image code input out work))[a.toNat]?).map UInt8.ofBitVec = _
    rw [load_get]
    by_cases h : 0x80000000 ≤ a.toNat ∧ a.toNat < 0x80000000 + (image code input out work).length
    · rw [ite_eq_left h, ite_eq_left h.1, Option.map_map, List.getElem?_eq_getElem (by omega)]; rfl
    · rw [ite_eq_right h]; split
      · rw [List.getElem?_eq_none (by omega)]; simp
      · simp
  all_goals simp [riscv, riscvObserve, riscvRegister, riscvMapping, rvState, regs, call, Std.ExtDHashMap.get?_insert]

/-- **RISC-V: for every code, every input of at most 2^20 bytes and every size of the blocks that fits into 2 GiB there is a start** -/
theorem start_exists_rv (code input : List UInt8) (out work : Nat) (hi : input.length ≤ 2 ^ 20)
    (h : code.length + input.length + out + work + 16 ≤ 2 ^ 31) :
    ∃ (s : riscv.State) (c : Call), StartCorrect riscv s c code input ∧ c.outputLength = out ∧ c.workLength = work :=
  ⟨_, _, startCorrect (rv_shows code input out work) hi (by decide) (by decide)
    (by show _ ≤ 0x100000000; omega) (by decide), rfl, rfl⟩

/-- **the machine takes a step exactly where the model retires an instruction**; a trap is no step -/
theorem rv_step (s t : St) : riscv.step s = some t ↔ Retires s t := by
  show riscvStep s = some t ↔ _
  unfold riscvStep Retires
  constructor
  · intro h; split at h
    · rename_i a b; cases h; exact ⟨⟨_, _, a⟩, b⟩
    · cases h
  · rintro ⟨⟨w, s1, a⟩, b⟩; rw [a, b]

end Proven.Top.Start
