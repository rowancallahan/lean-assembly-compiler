/- Last: the last theorem of a program's page, once for the three processors. Its statement has the compiler as a function from
bytes to bytes (`gen`), the machine, the start, the four ways a run can end, and the program's Lean `m`; no rule of how nano reads a text.
`check.py` compiles this file against the processor's build (Testing/trialexport/join). -/
import Nano.Main.NeverFull
import Nano.Expr.ChkEmit
open ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc
namespace Rfl

/-- **answer or a named error**: if `code` is what the compiler makes of `src`, every correctly started run of `code` ends in one of
* too little work memory (status −12);
* the answer `m input` in the output block (status 0, also if the answer is empty);
* the answer is longer than the output block (status −34).
Nano's own size limit (status −105) does not occur. `StopsWith` / `EndsWith` say that nothing else in memory changed.
It does NOT say which runs get the answer. -/
def AnswerOrError (M : Machine) (loaded : M.State → Call → List UInt8 → List UInt8 → Prop) (gen : List UInt8 → List UInt8)
    (src : List UInt8) (m : List UInt8 → List UInt8) : Prop :=
  ∀ (code input : List UInt8) (start : M.State) (call : Call),
    gen src = code → code ≠ [] → StartCorrect M start call code input → loaded start call code input →
    (∃ finish, StopsWith M oomFlag start call finish) ∨
    (((m input).length ≤ call.outputLength) ∧ (∃ finish, EndsWith M start call (m input) finish)) ∨
    ((call.outputLength < (m input).length) ∧ (∃ finish, StopsWith M roomStatus start call finish))

theorem answerOrError {M : Machine} {loaded : M.State → Call → List UInt8 → List UInt8 → Prop} {gen : List UInt8 → List UInt8}
    {src : List UInt8} {m : List UInt8 → List UInt8} {table : List (String × X × X)}
    (out : CompileOutcome M loaded (compileGen gen)) (never : NeverFull M loaded (compileGen gen))
    (reads : emitXs src = .ok table)
    (computes : ∀ input : List UInt8, input.length < 2 ^ 64 → Ev (progOf table) [.l input] mainX (.l (m input)))
    (small : src.length ≤ 2 ^ 20) : AnswerOrError M loaded gen src m := by
  intro code input start call made nonempty started hld
  have compiled : compileGen gen (SrcC.mk src) = some ⟨code, 1, fun inp => [.alloc (spaceC src inp)]⟩ := by
    subst made; unfold compileGen; exact ite_eq_left ⟨nonempty, small⟩
  have o := out src _ input start call ⟨compiled, started, hld⟩
  by_cases h : memoryNeeded ⟨code, 1, fun inp => [.alloc (spaceC src inp)]⟩ input ≤ call.workLength
  · have hin : input.length < 2 ^ 64 := Nat.lt_of_le_of_lt started.inputSmall (by decide)
    have run : srcRun ⟨src⟩ input = some (m input) :=
      slice_run (emitXs_slice reads) hin (never src _ input start call ⟨compiled, started, hld, h⟩) (computes input hin)
    obtain ⟨p, hp, hS⟩ : ∃ p, pOf src = some p ∧ Sem κC p input = .ok (m input) := by
      unfold srcRun at run
      obtain ⟨p, hp, h2⟩ := Option.bind_eq_some_iff.1 run
      refine ⟨p, hp, ?_⟩
      cases hs : Sem κC p input <;> simp [hs, Except.toOption] at h2
      rw [h2]
    obtain ⟨-, fit, big⟩ := (o.2 h p hp).2 (m input) hS
    by_cases f : (m input).length ≤ call.outputLength
    · exact .inr (.inl ⟨f, fit f⟩)
    · exact .inr (.inr ⟨Nat.lt_of_not_le f, big (Nat.lt_of_not_le f)⟩)
  · exact .inl (o.1 (Nat.lt_of_not_le h))

end Rfl
