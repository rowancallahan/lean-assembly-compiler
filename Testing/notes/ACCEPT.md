# ACCEPT: every program the compiler accepts is covered by the theorem

Branch `keep_round1_accept`, 2026-12-27, Lean 4.35.0-rc3. On `keep_round1_wave1` @ a22516d6.

## The theorem

`nano_theorem` speaks of a program only if the reference front end gives it a Lean term: `ExprSpec.emitXs src = .ok o`. Until now only a test
(`numrule/accept.py`) compared what the compiler accepts with what `emitXs` accepts, and it once missed 538 programs (TERM_CHECK.md). Now it is proved:

    ExprSpec.emitXs_of_accept (x : List UInt8) (hx : x.length ≤ 2 ^ 20) (h : NanoMain.mC x ≠ []) : ∃ o, emitXs x = .ok o
    ExprSpec.emitXs_of_compile (h : compileC s = some code) : ∃ o, emitXs s.text = .ok o

No other hypothesis. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

It does not say that Lean itself accepts the text, or that Lean makes the same term. Those stay tested, not proved (TERM_CHECK.md, NUM_RULE.md).

| file (`Nano/Expr/`) | what it proves |
|---|---|
| `ShapeP.lean` | the shape of every subterm the parser can return, and the slots it binds (`pDefs_shape`) |
| `EmitSome.lean` | the emitter succeeds on every such program that passes the number rule (`emitAll_some`) |
| `DdLow.lean` | the decision terms in what it writes are the expected ones (`emitAllL_dd`) |
| `AcceptP.lean` | the lexer, the names, `main`, the layout check, and the theorem |

`main_checks` step `joint` pins both: their axioms, and their exact statements (`Main/AcceptPin.lean` writes them out a second time, so a new hypothesis
does not type-check).

## What the proof found

Three kinds of program had no term. All are refused now.

1. `rd (if c then x else x) a`: the input variable as the value of an `if`. Only `ParSpec` accepted it; the compiler always refused it.
2. `rd (let k := a; x) a`: the same with `let`.
3. A def named `bgetN` or `bsetN`. The compiler accepted it, `emitXs` refused it, because these are names of nano's own helper functions
   in the term. No theorem covered such a program.

## For the owner's review: two changes to trusted definitions

**1. The grammar (`Nano/Parser/ParSpec.lean`) is narrower.** The input can no longer be the value of an `if` or a `let`. This changes no program
the compiler accepts: the proof that the compiler follows `ParSpec` still holds, with the narrower grammar.

| | old | new |
|---|---|---|
| `Ty.join`, first clause | `\| .bot, t => some t` | `\| .inp, _ \| _, .inp => none`, then the old clauses |
| `let x := v; b` | `.map fun (b, tb, r3, nx3) => (.letE …, tb, r3, nx3)` | `.bind fun (b, tb, r3, nx3) => if tb = .inp then none else some (.letE …, tb, r3, nx3)` |
| `let (x, y) := v; b` | the same `.map` | the same `.bind` |

**2. Two more forbidden def names** (`NameSpec.rootNames`, `Nano/Lexer/NameData.lean`): `bgetN`, `bsetN`. They are not names of Lean's library, so
`gen_names.py` has them in a list of its own, `EXTRA`, with the reason. This changes the compiler.

**3. Already in the number rule (NUM_RULE.md), for the same review.**
* `NumSpec.lean` went from 445 lines to 156. Gone: `shapeOk`, `lateOk`, `evt`, `mixIte`, `reach`, `marked`. Of the old rule only `nilOk` is left (what type
  `[]` has); it did not change.
* `NumLoc.lean` is deleted. Its job, telling which slots hold a `Nat`, is done by the same pass (`NumSpec.ty`), and `ExprSpec.natList` reads the
  answer from there.
* What users lose: 89 of the fixed test programs that the old rule accepted. A written type (`let v : UInt64 := …`) fixes 79 of them. The common cases are
  `let v := if c then 0 else 1; f v` and `let k := 3; a + k`.

Not trusted, for whoever adds a stage before the parser: `TokL` (`Nano/Lexer/ParTokWF.lean`) says that every name is made of bytes and is no word of the prelude.
Only def names must also have no dot and be no root name of Lean (`DefsGood`, `AcceptP.lean`); variables such as `p.x` are fine. `emitXs_of_toks` is the
coverage theorem from these two facts.

## Proposal for the owner: the headline without `emitXs` in its hypothesis

New file `Main/JointAccept.lean`. `nano_theorem` itself is unchanged; the new theorem follows from it. Only the wording needs a decision.

Old (`Joint.nano_theorem`): the reader must know that the reference front end reads the program.

    theorem nano_theorem (V) [SetTheory V] (machine) (compile) (H : CompileCorrect machine compile)
        (src) (o) (pre) (envPre)
        (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
        ∃ S : EmittedModel V envPre o,
          ∀ (compiled) (input) (startState) (call),
            ((compile ⟨src⟩ = some compiled) ∧ (NoCap src input) ∧ (StartCorrect machine startState call compiled.code input) ∧
              (memoryNeeded compiled input ≤ call.workLength)) →
            ∃ out, (S.MainDenotes input out) ∧ ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState))

New (`Joint.nano_theorem_compiled`): the reader must know that the compiler made code. The term `o` moves into the conclusion.

    theorem nano_theorem_compiled (V) [SetTheory V] (machine) (compile) (H : CompileCorrect machine compile) (hC : Accepts compile)
        (src) (compiled) (pre) (envPre)
        (h : (compile ⟨src⟩ = some compiled) ∧ (Close.PreludeOk pre envPre)) :
        ∃ o, (emitXs src = .ok o) ∧
          ∃ S : EmittedModel V envPre o,
            ∀ (input) (startState) (call),
              ((NoCap src input) ∧ (StartCorrect machine startState call compiled.code input) ∧ (memoryNeeded compiled input ≤ call.workLength)) →
              ∃ out, (S.MainDenotes input out) ∧ ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState))

`compile` can be any function here, so one more hypothesis is needed: `Accepts compile`, "what it compiles, nano's own compiler accepts too". It is gone once
the compiler is fixed:

| machine | `Accepts` | theorem |
|---|---|---|
| RISC-V | `accepts_C`, proved | `JointCloseRV.nano_theorem_compiled_rv` (`Main/JointAcceptRV.lean`), no `Accepts` in it |
| ARM | `accepts_nano`, proved | `JointCloseDM.nano_theorem_compiled_dm` (`Main/JointAcceptDM.lean`). NOT YET COMPILED: needs DeepMind's model |
| x86-64 | `accepts_x86` in `Main/JointAcceptX86.lean` | `JointCloseX86.nano_theorem_compiled_x86`, same file. NOT YET COMPILED: needs Kraken |

The four theorems about runs that stop need nothing new: `nano_stop_capacity` and `nano_stop_memory` never mention `emitXs`, and `nano_outcome` and
`nano_outcome_full` can get the same form if the owner wants it.
