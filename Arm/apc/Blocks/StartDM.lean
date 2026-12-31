/- `StartCorrect` and `LoaderMaps` can be met together on DeepMind's AArch64 model (Nano/Main/StartExists.lean), and the machine is
strict: where a load or a store is not allowed it stops. -/
import Nano.Main.StartExists
import Spec.ARM.DeepMind
import Spec.Loader
set_option autoImplicit false
namespace Proven.Top.Start
open Proven.Top.Alloc

/-- the memory of a loaded program: code may be read and executed, the rest read and written -/
def dmMem (code input : List UInt8) (out work : Nat) : Arm64.Memory :=
  ⟨fun a => if 0x80000000 ≤ a.toNat then
      (image code input out work)[a.toNat - 0x80000000]?.map fun b =>
        (some (if a.toNat < 0x80000000 + code.length then Arm64.Perm.rx else Arm64.Perm.rw), b.toBitVec)
    else none⟩

def dmState (code input : List UInt8) (out work : Nat) : Arm64.State :=
  let c := call 0x80000000 code input out work
  { pc := 0x80000000#64, mem := dmMem code input out work,
    regs := ⟨fun i => if i = 30 then c.returnAddress.toBitVec else if i = 0 then c.inputAddress.toBitVec
      else if i = 1 then input.length.toUInt64.toBitVec else if i = 2 then c.workAddress.toBitVec
      else if i = 3 then c.outputAddress.toBitVec else if i = 4 then (c.workAddress + work.toUInt64).toBitVec
      else if i = 14 then out.toUInt64.toBitVec else 0⟩ }

theorem dm_shows (code input : List UInt8) (out work : Nat) :
    Shows armDM (dmState code input out work) 0x80000000 code input out work := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_1 =>
    intro a
    show (if ((dmMem code input out work).perm a.toBitVec).isSome then
      some (UInt8.ofBitVec ((dmMem code input out work).read8 a.toBitVec)) else none) = _
    unfold Arm64.Memory.perm Arm64.Memory.read8 dmMem
    simp only [UInt64.toNat_toBitVec]
    by_cases h : 0x80000000 ≤ a.toNat
    · simp only [ite_eq_left h]; cases (image code input out work)[a.toNat - 0x80000000]? <;> rfl
    · simp only [ite_eq_right h]; rfl
  all_goals simp [armDM, armDMObserve, armMapping, dmState, call, Arm64.RegFile.read]

/-- a byte of the image, with its permission -/
theorem dm_perm (code input : List UInt8) (out work a : Nat) (h1 : 0x80000000 ≤ a) (h2 : a < 0x80000000 + endAt code input out work)
    (h3 : a < 2 ^ 32) : ∃ b, (dmMem code input out work).cells (BitVec.ofNat 64 a) =
      some (some (if a < 0x80000000 + code.length then Arm64.Perm.rx else Arm64.Perm.rw), b) := by
  have e : (BitVec.ofNat 64 a).toNat = a := by simp; omega
  refine ⟨((image code input out work)[a - 0x80000000]'(by rw [image_length]; omega)).toBitVec, ?_⟩
  simp only [dmMem, e]
  rw [ite_eq_left h1, List.getElem?_eq_getElem (by rw [image_length]; omega)]; rfl

/-- **ARM: for every code, every input of at most 2^20 bytes and every size of the blocks that fits into 1 GiB there is a start**, with
the code executable and the blocks readable and writable -/
theorem start_exists_dm (code input : List UInt8) (out work : Nat) (hi : input.length ≤ 2 ^ 20)
    (h : code.length + input.length + out + work + 16 ≤ 2 ^ 30) :
    ∃ (s : armDM.State) (c : Call), StartCorrect armDM s c code input ∧ LoaderMaps ArmDMExecutable ArmDMWritable s c code ∧
      c.outputLength = out ∧ c.workLength = work := by
  have hw : workAt code input out ≤ code.length + input.length + out + 7 := by unfold workAt; omega
  have hw' : code.length + input.length + out ≤ workAt code input out := by unfold workAt; omega
  have hn : endAt code input out work ≤ workAt code input out + work + 3 := by unfold endAt; omega
  have hn' : workAt code input out + work ≤ endAt code input out work := by unfold endAt; omega
  have small : ∀ n, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n q => by simpa using q
  refine ⟨_, _, startCorrect (dm_shows code input out work) hi (by decide) (by decide)
    (by show _ ≤ 0xC0000000; omega) (by decide), ⟨?_, ?_⟩, rfl, rfl⟩
  · intro a h1 h2
    replace h1 : 0x80000000 ≤ a := h1
    replace h2 : a < 0x80000000 + code.length := h2
    obtain ⟨b, hb⟩ := dm_perm code input out work a h1 (by omega) (by omega)
    show (dmMem code input out work).canExec _ 1 = true
    simp [Arm64.Memory.canExec, Arm64.Memory.allPerm, Arm64.Memory.perm, hb, h2]; decide
  · intro a hh
    have hh : 0x80000000 + code.length ≤ a ∧ a < 0x80000000 + endAt code input out work := by
      simp only [call] at hh; rw [small _ (by omega), small _ (by omega), small _ (by omega)] at hh; omega
    obtain ⟨b, hb⟩ := dm_perm code input out work a (by omega) hh.2 (by omega)
    rw [ite_eq_right (by omega)] at hb
    constructor
    · show (dmMem code input out work).canRead _ 1 = true
      simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Arm64.Memory.isLazyFree, Arm64.Memory.perm, hb]
      decide
    · show (dmMem code input out work).canWrite _ 1 = true
      simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.perm, hb]; decide

/-- **a machine that has stopped takes no step, and is not `configured`**: an ending with `configured` is one without a fault -/
theorem dm_stopped (s : Arm64.State) : (¬ armDM.configured s) → armDM.step s = none := by
  intro h
  show armDMStep s = none
  unfold armDMStep; split
  · rename_i q; exact absurd q h
  · rfl

end Proven.Top.Start
