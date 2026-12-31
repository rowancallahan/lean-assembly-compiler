/- Testing/membound/Proposal: PROPOSAL for a clause that bounds `memoryNeeded`.  Nothing in Spec/ changes.

Step 1 (`named_bounded` below): the clause for named programs: the compiler ACCEPTS each and reports at most its bound.
A compiler that rejects them, or reports absurd memory needs, fails it.  The list can grow later.  For `compileC` the
bounds are proved without hypotheses (`named_need`); acceptance needs the four `hy` of End.lean, which are TESTED
(Parser.lean), NOT PROVED.

Step 2 (not proved): a clause for every program.  `memoryNeeded` at most
    1024 * text length + frame * depth + Σ over every list the SOURCE run builds (40 * its length + 64)
`depth` = the deepest chain of calls in the source run.  40 and 64 are what `Push.topAt_le` gives for one list; 1024 and
`frame` are guesses until the proof fixes them.

What the proof takes:
 1. `usage`: an evaluator like `Sem` that also returns (elements of all lists built, their number, call depth).
 2. A heap invariant for any number of lists: top ≤ base + Σ over size classes (blocks ever taken * block size).
    `Push.Grows` is the case of one list.
 3. A simulation of `semAtF` by `usage`, by induction over the program as in `Run/`: stack ≤ frame * depth, and each
    source list costs at most its blocks.  This replaces the existential bound `unif_fin` in SelfHost/Bridge/MainConv.
 4. `frame` computed from the program text.
This version does not need the compiler to free anything.

Step 3 (stronger): replace Σ by `most lists alive at once * (40 * longest + 64)`.  A loop that builds and drops a list in
every round is linear in step 2's bound times the rounds; here it is constant.  It needs, in addition, a theorem that the
ownership stage frees every list that is dead in the source.  I have not checked that this is true. -/
import End

set_option autoImplicit false
namespace MemBound
open Proven.Top Proven.Top.Alloc NanoMain

structure Named where
  text : List UInt8
  bound : Nat → Nat

def named : List Named :=
  [⟨copyText, fun n => 631 + 40 * n⟩, ⟨upperText, fun n => 631 + 40 * n⟩, ⟨sumText, fun _ => 631⟩,
   ⟨Witness.x2, fun _ => 631⟩]

/-- the memory half of the clause; alone it holds of a compiler that accepts nothing -/
def NeedBounded (compile : SrcC → Option CompiledA) : Prop :=
  ∀ p ∈ named, ∀ compiled, compile ⟨p.text⟩ = some compiled → ∀ input : List UInt8, input.length ≤ maxInput →
    memoryNeeded compiled input ≤ p.bound input.length

theorem named_need : NeedBounded compileC := by
  intro p hp compiled hc input h
  unfold compileC at hc
  split at hc
  · cases hc
    have need : memoryNeeded ⟨mC p.text, 1, fun inp => [.alloc (spaceC p.text inp)]⟩ input = spaceC p.text input := by
      simp [memoryNeeded, peak, inUse]
    rw [need]
    simp only [named, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact copy_space input h
    · exact upper_space input h
    · exact sum_space input h
    · exact ex1_space input
  · cases hc

/-- the clause for named programs -/
def Bounded (compile : SrcC → Option CompiledA) : Prop :=
  (∀ p ∈ named, (compile ⟨p.text⟩).isSome) ∧ NeedBounded compile

/-- under the four parser runs `hy`: tested by Parser.lean, not proved -/
theorem named_bounded (hc : C.y16 (C.s10 copyText) = ParSpec.serialize (pushProg copyVal))
    (hu : C.y16 (C.s10 upperText) = ParSpec.serialize (pushProg upperVal))
    (hs : C.y16 (C.s10 sumText) = ParSpec.serialize sumProg) (h1 : C.y16 (C.s10 Witness.x2) = Witness.a2) :
    Bounded compileC := by
  refine ⟨fun p hp => ?_, named_need⟩
  have some_of : ∀ {t a b}, Runs1G t a b → (compileC ⟨t⟩).isSome := fun ⟨c, h, _⟩ => by rw [h]; rfl
  simp only [named, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact some_of (copy_runs1G hc)
  · exact some_of (upper_runs1G hu)
  · exact some_of (sum_runs1G hs)
  · exact some_of (ex1_runs1G h1)

/-- what one source run does with memory; `usage` (step 2, item 1) is not written -/
structure Usage where
  elements : Nat
  lists : Nat
  depth : Nat

/-- step 2's clause, for a given `usage` and frame size -/
def UsageBounded (usage : SrcC → List UInt8 → Usage) (frame : SrcC → Nat) (compile : SrcC → Option CompiledA) : Prop :=
  ∀ src compiled input, compile src = some compiled → input.length ≤ maxInput → (Program.run src input).isSome →
    let u := usage src input
    memoryNeeded compiled input ≤ 1024 * src.text.length + frame src * u.depth + 40 * u.elements + 64 * u.lists

#print axioms named_need
#print axioms named_bounded
end MemBound
