/- Kraken-bound: `StartCorrect` and `LoaderMaps` can be met together on `x86K` (Nano/Main/StartExists.lean).  That the machine is strict:
KLoad.lean. -/
import Nano.Main.StartExists
import Spec.Loader
import Spec.X86.Kraken
set_option autoImplicit false
namespace Proven.Top.Start
open Proven.Top.Alloc
open Kraken.X64 hiding MachineState

/-- write `bs` at `a, a+1, ...` -/
def loadX : DataMem → Nat → List UInt8 → DataMem
  | m, _, [] => m
  | m, a, b :: bs => loadX (m.insert (BitVec.ofNat 64 a) b) (a + 1) bs

theorem loadX_get : ∀ (bs : List UInt8) (m : DataMem) (a : Nat) (k : BitVec 64), a + bs.length ≤ 2 ^ 64 →
    (loadX m a bs)[k]? = if a ≤ k.toNat ∧ k.toNat < a + bs.length then bs[k.toNat - a]? else m[k]? := by
  intro bs
  induction bs with
  | nil => intro m a k _; simp [loadX]; omega
  | cons b bs ih =>
    intro m a k hl
    rw [List.length_cons] at hl
    rw [loadX, ih _ _ _ (by omega), Std.ExtHashMap.getElem?_insert]
    have e : (BitVec.ofNat 64 a == k) = decide (a = k.toNat) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    by_cases h1 : a + 1 ≤ k.toNat ∧ k.toNat < a + 1 + bs.length
    · rw [ite_eq_left h1, ite_eq_left (by simp; omega)]
      obtain ⟨j, hj⟩ : ∃ j, k.toNat = a + 1 + j := ⟨k.toNat - (a + 1), by omega⟩
      simp [hj, show a + 1 + j - a = j + 1 by omega]
    · rw [ite_eq_right h1]
      by_cases h2 : a = k.toNat
      · simp [← h2]
      · rw [ite_eq_right (by simpa using h2), ite_eq_right (by simp; omega)]

/-- code in the code map, the rest in Kraken's data memory -/
def xState (code input : List UInt8) (out work : Nat) : X86KState :=
  let c := call 0x80000000 code input out work
  { core := ⟨{ regs := { r15 := c.returnAddress, rdi := c.inputAddress, rsi := input.length.toUInt64,
                         rdx := c.workAddress, rsp := (c.workAddress + work.toUInt64),
                         r8 := c.outputAddress, r9 := out.toUInt64 },
               dmem := loadX ∅ (0x80000000 + code.length) ((image code input out work).drop code.length) }, Int64.ofBitVec 0x80000000#64⟩,
    code := fun a => if 0x80000000 ≤ a.toNat then code[a.toNat - 0x80000000]? else none, oracle := fun _ => 0, tick := 0 }

theorem x_dmem (code input : List UInt8) (out work : Nat) (h : endAt code input out work ≤ 2 ^ 32)
    (hc : code.length ≤ endAt code input out work) (k : BitVec 64) :
    (xState code input out work).core.data.dmem[k]? =
      if 0x80000000 + code.length ≤ k.toNat then (image code input out work)[k.toNat - 0x80000000]? else none := by
  have hl := image_length code input out work
  show (loadX ∅ (0x80000000 + code.length) ((image code input out work).drop code.length))[k]? = _
  rw [loadX_get _ _ _ _ (by rw [List.length_drop]; omega), List.length_drop]
  by_cases h1 : 0x80000000 + code.length ≤ k.toNat
  · rw [ite_eq_left h1]; split
    · rw [List.getElem?_drop, show code.length + (k.toNat - (0x80000000 + code.length)) = k.toNat - 0x80000000 by omega]
    · rw [List.getElem?_eq_none (by omega)]; simp
  · rw [ite_eq_right h1, ite_eq_right (by omega)]; simp

theorem x_shows (code input : List UInt8) (out work : Nat) (h : endAt code input out work ≤ 2 ^ 32)
    (hc : code.length ≤ endAt code input out work) : Shows x86K (xState code input out work) 0x80000000 code input out work := by
  refine ⟨trivial, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_1 =>
    intro a
    show (match (xState code input out work).code a with
      | some b => some b | none => (xState code input out work).core.data.dmem[a.toBitVec]?) = _
    rw [x_dmem _ _ _ _ h hc, UInt64.toNat_toBitVec]
    show (match (if 0x80000000 ≤ a.toNat then code[a.toNat - 0x80000000]? else none) with | some b => some b | none => _) = _
    by_cases h1 : 0x80000000 ≤ a.toNat
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : a.toNat - 0x80000000 < code.length
      · rw [List.getElem?_eq_getElem h2, image, List.append_assoc, List.getElem?_append_left h2, List.getElem?_eq_getElem h2]
      · rw [List.getElem?_eq_none (by omega)]; exact ite_eq_left (by omega)
    · rw [ite_eq_right h1, ite_eq_right h1]; exact ite_eq_right (by omega)
  all_goals rfl

/-- **x86-64: for every code, every input of at most 2^20 bytes and every size of the blocks that fits into 1 GiB there is a start**, with
the code executable and the blocks readable and writable -/
theorem start_exists_x86 (code input : List UInt8) (out work : Nat) (hi : input.length ≤ 2 ^ 20)
    (h : code.length + input.length + out + work + 16 ≤ 2 ^ 30) :
    ∃ (s : x86K.State) (c : Call), StartCorrect x86K s c code input ∧ LoaderMaps X86Executable X86Writable s c code ∧
      c.outputLength = out ∧ c.workLength = work := by
  have hw : workAt code input out ≤ code.length + input.length + out + 7 := by unfold workAt; omega
  have hw' : code.length + input.length + out ≤ workAt code input out := by unfold workAt; omega
  have hn : endAt code input out work ≤ workAt code input out + work + 3 := by unfold endAt; omega
  have hn' : workAt code input out + work ≤ endAt code input out work := by unfold endAt; omega
  have hl := image_length code input out work
  have small : ∀ n, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n q => by simpa using q
  refine ⟨_, _, startCorrect (x_shows code input out work (by omega) (by omega)) hi (by decide) (by decide)
    (by show _ ≤ 0xC0000000; omega) (by decide), ⟨?_, ?_⟩, rfl, rfl⟩
  · intro a h1 h2
    replace h1 : 0x80000000 ≤ a := h1
    replace h2 : a < 0x80000000 + code.length := h2
    show (if 0x80000000 ≤ (UInt64.ofNat a).toNat then code[(UInt64.ofNat a).toNat - 0x80000000]? else none).isSome
    rw [small _ (by omega), ite_eq_left h1, List.getElem?_eq_getElem (by omega)]; rfl
  · intro a hh
    have hh : 0x80000000 + code.length ≤ a ∧ a < 0x80000000 + endAt code input out work := by
      simp only [call] at hh; rw [small _ (by omega), small _ (by omega), small _ (by omega)] at hh; omega
    constructor
    · rw [x_dmem _ _ _ _ (by omega) (by omega), show (BitVec.ofNat 64 a).toNat = a by simp; omega, ite_eq_left hh.1,
        List.getElem?_eq_getElem (by omega)]; rfl
    · show (if 0x80000000 ≤ (UInt64.ofNat a).toNat then code[(UInt64.ofNat a).toNat - 0x80000000]? else none) = none
      rw [small _ (by omega), ite_eq_left (by omega)]; exact List.getElem?_eq_none (by omega)

end Proven.Top.Start
