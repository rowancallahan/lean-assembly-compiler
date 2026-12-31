/- **The theorems about compiled code speak about something**: for any code, any input of at most 2^20 bytes and any sizes of the output
and work blocks that fit, there is a start state as `StartCorrect` wants it.  Here for any machine, from a state that shows one memory
image and nine registers; the machines supply that state (StartRv.lean, Arm/apc/Blocks/StartDM.lean, Testing/x86/X86K/StartX86.lean).
The numbers 2^20 and the size of RAM are written out, so that a change in Spec/ that makes the theorems empty is noticed. -/
import Spec.Top
set_option autoImplicit false
namespace Proven.Top.Start

/-- where the work block starts, counted from the start of the code: after code, input and output, at a multiple of 8 -/
def workAt (code input : List UInt8) (out : Nat) : Nat := (code.length + input.length + out + 7) / 8 * 8
/-- where the return address is: after the work block, at a multiple of 4 -/
def endAt (code input : List UInt8) (out work : Nat) : Nat := (workAt code input out + work + 3) / 4 * 4
/-- the memory, from the start of the code on: code, input, zeros up to the return address -/
def image (code input : List UInt8) (out work : Nat) : List UInt8 :=
  code ++ input ++ List.replicate (endAt code input out work - (code.length + input.length)) 0

/-- the call: all blocks one after another from `base` on -/
def call (base : Nat) (code input : List UInt8) (out work : Nat) : Call where
  returnAddress := UInt64.ofNat (base + endAt code input out work)
  inputAddress := UInt64.ofNat (base + code.length)
  inputLength := input.length
  workAddress := UInt64.ofNat (base + workAt code input out)
  workLength := work
  outputAddress := UInt64.ofNat (base + (code.length + input.length))
  outputLength := out

theorem image_length (code input : List UInt8) (out work : Nat) :
    (image code input out work).length = endAt code input out work := by
  simp only [image, List.length_append, List.length_replicate, endAt, workAt]; omega

/-- the state `m` shows the image at `base`, nothing outside, and the registers of the call -/
structure Shows (machine : Machine) (s : machine.State) (base : Nat) (code input : List UInt8) (out work : Nat) : Prop where
  configured : machine.configured s
  pc : (machine.observe s).programCounter = UInt64.ofNat base
  memory : ∀ a : UInt64, (machine.observe s).memory a =
    if base ≤ a.toNat then (image code input out work)[a.toNat - base]? else none
  returnRegister : (machine.observe s).register machine.mapping.returnAddress = (call base code input out work).returnAddress
  inputRegister : (machine.observe s).register machine.mapping.inputAddress = (call base code input out work).inputAddress
  lengthRegister : (machine.observe s).register machine.mapping.inputLength = input.length.toUInt64
  workRegister : (machine.observe s).register machine.mapping.workAddress = (call base code input out work).workAddress
  workTopRegister : (machine.observe s).register machine.mapping.workTop =
    (call base code input out work).workAddress + work.toUInt64
  outputRegister : (machine.observe s).register machine.mapping.outputAddress = (call base code input out work).outputAddress
  outputRoomRegister : (machine.observe s).register machine.mapping.outputRoom = out.toUInt64

section
variable {machine : Machine} {s : machine.State} {base : Nat} {code input : List UInt8} {out work : Nat}

theorem at_offset (h : Shows machine s base code input out work) {a k : Nat} (hk : base + (a + k) < 2 ^ 64) :
    (machine.observe s).memory (UInt64.ofNat (base + a) + k.toUInt64) = (image code input out work)[a + k]? := by
  have e : (UInt64.ofNat (base + a) + k.toUInt64).toNat = base + (a + k) := by
    simp [UInt64.toNat_add, Nat.toUInt64]; omega
  rw [h.memory, e, ite_eq_left (by omega)]; congr 1; omega

theorem mapM_get {β : Type} : ∀ (l : List β) (f : Nat → Option β), (∀ k < l.length, f k = l[k]?) →
    (List.range l.length).mapM f = some l := by
  intro l
  induction l with
  | nil => intro f _; rfl
  | cons b l ih =>
    intro f h
    have h0 := h 0 (by simp)
    have hs := ih (fun k => f (k + 1)) fun k hk => by simpa using h (k + 1) (by simp; omega)
    rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons, h0, List.mapM_map]
    simp only [List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some]
    rw [show (f ∘ Nat.succ) = fun k => f (k + 1) from rfl, hs]; rfl

/-- **a state that shows image and registers is a correct start** -/
theorem startCorrect (h : Shows machine s base code input out work) (hi : input.length ≤ 2 ^ 20) (hb : base % 8 = 0)
    (hs : machine.ramStart ≤ base) (he : base + (code.length + input.length + out + work + 16) ≤ machine.ramEnd)
    (hr : machine.ramEnd ≤ 2 ^ 32) : StartCorrect machine s (call base code input out work) code input := by
  have hw : workAt code input out ≤ code.length + input.length + out + 7 := by unfold workAt; omega
  have hw' : code.length + input.length + out ≤ workAt code input out := by unfold workAt; omega
  have hw8 : workAt code input out % 8 = 0 := by unfold workAt; omega
  have hn : endAt code input out work ≤ workAt code input out + work + 3 := by unfold endAt; omega
  have hn' : workAt code input out + work ≤ endAt code input out work := by unfold endAt; omega
  have hn4 : endAt code input out work % 4 = 0 := by unfold endAt; omega
  have hl := image_length code input out work
  have small : ∀ n, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n q => by simpa using q
  have hpc : (machine.observe s).programCounter.toNat = base := by rw [h.pc, small _ (by omega)]
  have present : ∀ a n, a + n ≤ endAt code input out work → Present (machine.observe s) (UInt64.ofNat (base + a)) n := by
    intro a n q k hk
    rw [at_offset h (by omega), List.getElem?_eq_getElem (by omega)]; rfl
  refine ⟨h.configured, ?_, ?_, rfl, hi, h.returnRegister, h.inputRegister, h.lengthRegister, h.workRegister, h.workTopRegister,
    h.outputRegister, h.outputRoomRegister, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine mapM_get code _ fun k hk => ?_
    rw [h.pc, show base = base + 0 from rfl, at_offset h (by omega), image, List.append_assoc, List.getElem?_append_left (by omega)]
    simp
  · refine mapM_get input _ fun k hk => ?_
    show (machine.observe s).memory (UInt64.ofNat (base + code.length) + k.toUInt64) = _
    rw [at_offset h (by omega), image, List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
    congr 1; omega
  · rw [hpc]; omega
  · show (UInt64.ofNat _).toNat % 4 = 0; rw [small _ (by omega)]; omega
  · show (UInt64.ofNat _).toNat % 8 = 0; rw [small _ (by omega)]; omega
  · refine Or.inr ?_; show _ ≤ (UInt64.ofNat _).toNat; rw [small _ (by omega)]; show _ + code.length ≤ _; rw [hpc]; omega
  · show _ ≤ (UInt64.ofNat _).toNat ∧ (UInt64.ofNat _).toNat + 4 ≤ _; rw [small _ (by omega)]; omega
  · show (machine.observe s).memory (UInt64.ofNat _) = none
    rw [h.memory, small _ (by omega), ite_eq_left (by omega)]; exact List.getElem?_eq_none (by omega)
  · intro b hb
    simp only [Call.blocks, call, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> dsimp only <;> first | rw [hpc]; omega | rw [small _ (by omega)]; omega
  · simp only [Call.blocks, call, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, Apart, false_implies, implies_true, hpc]
    rw [small _ (by omega), small _ (by omega), small _ (by omega)]; omega
  · exact present _ _ (by simp only [call]; omega)
  · exact present _ _ (by simp only [call]; omega)
end

end Proven.Top.Start
