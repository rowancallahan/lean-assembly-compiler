/- Testing/membound/OnX86: the same for nano's x86-64 compiler `compileNanoX86` on Kraken's model.  No hypothesis.  Kept
apart from the rest: Kraken is about to be updated. -/
import Serve
import X86
import X86K.XRelease
import SparseX86

set_option autoImplicit false
namespace MemBound
open Proven.Top Proven.Top.Alloc NanoMain X86K

/-- the translator's output length, from a run of the sparse translator (SparseX86.lean): on the list form the kernel runs
out of memory -/
theorem e126_length (x : List UInt8) (a : List UInt64) (n : Nat)
    (gen : (C.e72 16777216 (C.e70 a C.g_999) 0 == 0) = false)
    (len : (CS.e124 (CS.ofList (C.e70 a C.g_999))).n = n) (small : n ≤ 2 ^ 20) : (C.e126 x a).length = n := by
  have w : C.e124 (C.e70 a C.g_999) = CS.abs (CS.e124 (CS.ofList (C.e70 a C.g_999))) := by
    rw [← CS.e124_abs, CS.abs_ofList]
  have wl : (C.e124 (C.e70 a C.g_999)).length = n := by rw [w, CS.abs_length, len]
  unfold C.e126
  simp only [gen, Bool.false_eq_true, ite_false]
  have out := e131_gen x (C.e124 (C.e70 a C.g_999)) (by omega) 1073741824 0 [] (by omega) (by omega)
  rw [show (0 : Nat).toUInt64 = 0 from rfl] at out
  rw [out, List.nil_append, List.drop_zero]
  unfold bs
  rw [List.length_map, wl]

theorem e126_ok (x : List UInt8) (a : List UInt64) (n : Nat)
    (gen : (C.e72 16777216 (C.e70 a C.g_999) 0 == 0) = false)
    (len : (CS.e124 (CS.ofList (C.e70 a C.g_999))).n = n) (small : n ≤ 2 ^ 20) (pos : n ≠ 0) :
    (C.e126 x a).length ≠ 0 ∧ (C.e126 x a).length ≤ 2 ^ 20 := by
  rw [e126_length x a n gen len small]; exact ⟨pos, small⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem x86_bytes : ∀ q ∈ fronts, (C.e126 q.1 q.2).length ≠ 0 ∧ (C.e126 q.1 q.2).length ≤ 2 ^ 20 := by
  intro q hq
  simp only [fronts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact e126_ok _ _ 1637 (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  · exact e126_ok _ _ 2026 (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  · exact e126_ok _ _ 1694 (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  · exact e126_ok _ _ 1548 (by decide +kernel) (by decide +kernel) (by omega) (by omega)

theorem x86_gives : Gives genNanoX86 := gives_of C.e126 x86_bytes

theorem compileNanoX86_serves : CompileServes compileNanoX86 SrcC.mk := serves_gen x86_gives

theorem compileNanoX86_ends : Ends x86K X86Executable X86Writable compileNanoX86 :=
  ends_gen C_correct_release_x86K
    (fun code input ol wl small fit => StartWitness.x86_start_exists code input ol wl small fit) x86_gives

/-- PLANTED: the right output with an error number (-34, -12) or with the 1 of before 2027 is refused -/
theorem compileNanoX86_right_must_say_0 : ¬ RightButSays x86K X86Executable X86Writable compileNanoX86 outputFlag ∧ ¬ RightButSays x86K X86Executable X86Writable compileNanoX86 oomFlag ∧ ¬ RightButSays x86K X86Executable X86Writable compileNanoX86 1 :=
  ⟨right_must_say_0 compileNanoX86_ends (by decide), right_must_say_0 compileNanoX86_ends (by decide), right_must_say_0 compileNanoX86_ends (by decide)⟩

/-- **the two statements stand together**: correct, and it serves the listed programs -/
theorem compileNanoX86_correct_serves : (CompileCorrectLoaded x86K X86Executable X86Writable compileNanoX86) ∧ (CompileServes compileNanoX86 SrcC.mk) := ⟨C_correct_release_x86K, compileNanoX86_serves⟩

theorem compileNanoX86_long : EndsLong x86K X86Executable X86Writable compileNanoX86 := ends_long_gen C_reports_release_x86K
    (fun code input ol wl small fit => StartWitness.x86_start_exists code input ol wl small fit) x86_gives

/-- PLANTED: another number is refused, the one before 2027 too -/
theorem compileNanoX86_other_refused : ¬ SaysOther x86K X86Executable X86Writable compileNanoX86 0 ∧
    ¬ SaysOther x86K X86Executable X86Writable compileNanoX86 oomFlag ∧ ¬ SaysOther x86K X86Executable X86Writable compileNanoX86 0xFFFFFFFFFFFFFFFD :=
  ⟨says_other_refused compileNanoX86_long (by decide), says_other_refused compileNanoX86_long (by decide), says_other_refused compileNanoX86_long (by decide)⟩

theorem compileNanoX86_small : EndsSmall x86K X86Executable X86Writable compileNanoX86 := ends_small_gen C_reports_release_x86K
    (fun code input ol wl small fit => StartWitness.x86_start_exists code input ol wl small fit) x86_gives

/-- PLANTED: another number is refused, the one before 2027 too -/
theorem compileNanoX86_small_other_refused : ¬ SmallSaysOther x86K X86Executable X86Writable compileNanoX86 0 ∧
    ¬ SmallSaysOther x86K X86Executable X86Writable compileNanoX86 outputFlag ∧ ¬ SmallSaysOther x86K X86Executable X86Writable compileNanoX86 0xFFFFFFFFFFFFFFFF :=
  ⟨small_other_refused compileNanoX86_small (by decide), small_other_refused compileNanoX86_small (by decide), small_other_refused compileNanoX86_small (by decide)⟩

theorem compileNanoX86_wrong_refused : Refused compileNanoX86 := wrong_refused _

#print axioms compileNanoX86_serves
#print axioms compileNanoX86_ends
#print axioms compileNanoX86_right_must_say_0
#print axioms compileNanoX86_wrong_refused
#print axioms compileNanoX86_correct_serves
#print axioms compileNanoX86_long
#print axioms compileNanoX86_other_refused
#print axioms compileNanoX86_small
#print axioms compileNanoX86_small_other_refused
end MemBound
