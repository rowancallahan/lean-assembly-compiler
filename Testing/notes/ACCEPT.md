# ACCEPT: every program the compiler accepts is covered by the theorem

Branch `keep_round1_accept`, 2026-12-27, Lean 4.35.0-rc3. From `keep_round1_numfix` @ 3ff97a34.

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

The token relations of the proofs (`NmOK` in `Nano/Lexer/ParTokWF.lean`, not trusted) now also say that a name has no dot, is made of bytes and is not a
word of the prelude.
