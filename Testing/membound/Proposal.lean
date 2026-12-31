/- Testing/membound/Proposal: nano's `compileC` satisfies the clause of Clause.lean.  No hypothesis.

NOT PART OF THE PROPOSAL, a note: a clause for EVERY program (rather than named ones) could read
`memoryNeeded ≤ c * text length + frame * call depth + Σ over every list the source run builds (40 * length + 64)`.
It needs an evaluator that counts those and a simulation of the heap semantics by it; neither is written. -/
import Clause
import End

set_option autoImplicit false
namespace MemBound
open Proven.Top Proven.Top.Alloc NanoMain

/-! the bytes of the clause's texts are the texts that the proofs are about -/
theorem copy_text : copyProgram.text.toUTF8.toList = copyText := rfl
theorem upper_text : upperProgram.text.toUTF8.toList = upperText := rfl
theorem sum_text : sumProgram.text.toUTF8.toList = sumText := rfl
theorem first_text : firstPlusSixProgram.text.toUTF8.toList = Witness.x2 := rfl

/-! the clause's plain meanings are the meanings that were proved -/
theorem up_byte (b : UInt8) : up b = if 97 ≤ b ∧ b ≤ 122 then b - 32 else b := by
  have : ∀ k : Fin 256, up (UInt8.ofNat k.val)
      = if 97 ≤ UInt8.ofNat k.val ∧ UInt8.ofNat k.val ≤ 122 then UInt8.ofNat k.val - 32 else UInt8.ofNat k.val := by
    decide +kernel
  have h := this ⟨b.toNat, b.toNat_lt⟩
  simpa using h

theorem total_byte : ∀ (l : List UInt8) (a : UInt64),
    (l.foldl (fun a b => a + b.toUInt64) a).toUInt8 = l.foldl (· + ·) a.toUInt8
  | [], a => rfl
  | b :: l, a => by
    rw [List.foldl_cons, List.foldl_cons, total_byte l, UInt64.toUInt8_add, UInt8.toUInt8_toUInt64]

theorem first_byte (x : List UInt8) : Ex1.m x = [x.headD 0 + 6] := by
  have h : x.headD 0 = x.getD 0 0 := by cases x <;> rfl
  show [(Ex1.a (rd x 0) 2).toUInt8] = _
  rw [h]; unfold Ex1.a rd
  rw [UInt64.toUInt8_add, show ((0 : UInt64).toNat) = 0 from rfl, UInt8.toUInt8_toUInt64]; rfl

theorem serves_of (p : NamedProgram) (bytes : List UInt8) (answer : List UInt8 → List UInt8) (bound : Nat → Nat)
    (text : p.text.toUTF8.toList = bytes) (same : ∀ x, answer x = p.meaning x)
    (mean : ∀ x, x.length ≤ maxInput → srcRun ⟨bytes⟩ x = some (answer x))
    (runs : Runs1G bytes answer bound) (fits : ∀ n, bound n ≤ memoryRoom n) :
    (∀ input, input.length ≤ maxInput → Program.run (SrcC.mk p.text.toUTF8.toList) input = some (p.meaning input)) ∧
    ∃ compiled, compileC (SrcC.mk p.text.toUTF8.toList) = some compiled ∧
      ∀ input, input.length ≤ maxInput → memoryNeeded compiled input ≤ memoryRoom input.length := by
  obtain ⟨c, hc, h⟩ := runs
  rw [text]
  refine ⟨fun x hx => ?_, c, hc, fun x hx => Nat.le_trans (h x hx).1 (fits _)⟩
  show srcRun ⟨bytes⟩ x = _
  rw [mean x hx, same]

theorem compileC_serves : CompileServes compileC SrcC.mk := by
  intro p hp
  simp only [named, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact serves_of _ _ _ _ copy_text (fun _ => rfl) copy_mean copy_runs1G (fun n => by unfold memoryRoom; omega)
  · exact serves_of _ _ _ _ upper_text (fun x => List.map_congr_left fun b _ => up_byte b) upper_mean upper_runs1G
      (fun n => by unfold memoryRoom; omega)
  · exact serves_of _ _ _ _ sum_text (fun x => by
      show [(total x).toUInt8] = [x.foldl (· + ·) 0]
      unfold total; rw [total_byte]; rfl) sum_mean sum_runs1G (fun n => by unfold memoryRoom; omega)
  · exact serves_of _ _ _ _ first_text first_byte (fun x _ => NanoMain.Ex1.cert x) ex1_runs1G
      (fun n => by unfold memoryRoom; omega)

#print axioms compileC_serves
end MemBound
