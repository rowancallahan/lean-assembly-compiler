# FE_FUN: definitions written with `fun` or with equations (keep_round1_fefun)

Base: keep_round1_final-green @ c20cb515, then merged with keep_round1_strictgaps @ b05e1272. One new desugar stage, `FunSpec.fnDs` (Nano/Lexer/FunSpec.lean, trusted; code
`t127`, proof FunSound.lean), the first after the scope frame. It rewrites the token words of a def to the
named-parameter form, so the later stages and the parser are unchanged.

## The 13 rejected programs (NN_TRIAGE row 1)

| form | programs | now |
|---|--:|---|
| header type with arrows, body `fun a b c => e`: plain, on a new line, with `->`, with `_`, with one or two typed groups, `λ`, `↦`, after a named parameter | 9 | accepted |
| the same with other types (p168) | 1 | accepted |
| `def g : A → B → C → R \| a, b, c => e` | 1 | accepted |
| `def f : Nat → … := fun n x i a => match n with \| 0 => … \| n + 1 => …` (p419) | 1 | rejected: `match n with` as a fuel loop is FE_FUEL's open item |
| `e \|> fun o => o` (p249) | 1 | rejected: an applied `fun`, not a definition form |

## Accepted forms

| form | becomes |
|---|---|
| `def f (a : A) : B → C → R := fun b c => e` (`λ`, `↦`, `_`, nested `fun b => fun c =>`) | `def f (a : A) (b : B) (c : C) : R := e` |
| typed groups `fun (b c : B) (d : D) => e` | the same; the type must be the header's, word for word |
| `… \| a, b, c => e`, one clause, only names and `_` | the same |
| `… \| 0 => e \| 1 \| 2 => e' \| n => e''`; two parameters `\| 0, _ => e \| _, _ => e'`; also after `:= fun` | `(## : B) : R := match ## with \| …` (`##`, `###`: names no text can spell) |

Every arrow of the type needs its parameter. Numerals keep their type: patterns and bodies go through the existing
`match` stage, and `NumSpec` types them after the rewrite, in the def Lean elaborates too.

**Names in patterns** (`chk`, all programs): a pattern that repeats a name (`let (x, x) := …`, `| (b, b) =>`) or uses a
core constructor as a name (`none some true false isTrue isFalse`) is rejected, and `rfl` is a reserved word. Green
accepted these; Lean rejects them. The list is Lean's: `names/dump_ctors.lean` prints the constructors and
`@[match_pattern]` names a file without imports sees unqualified, and `fun_probe.py` fails if it differs from `FunSpec.ctors` + `rfl`.

## Rejected although Lean accepts
- `fun` anywhere else: argument, value of a `let`, applied, returned; a parameter that is a function.
- Too few binders for the type's arrows (a returned function), equations on three or more parameters unless all are names.
- A `match` or `let` inside a `let` value or inside parentheses of an equation body (`flat`). Lean elaborates such a value
  late there: with `let v := (match n with | 1 => a | _ => n)`, `if v < 5` makes 5 a `Nat` and Lean rejects the def.
  Only the numeral cases are wrong; the test rejects all, to stay short. Write the def with named parameters instead.
- A typed binder whose type is spelled differently from the header's.

## Programs that need closures (not in scope)
- Probe set (525 programs): 3 rejected programs use a `fun` that is no definition form. All three apply it on the spot
  (`(fun x => x + 1) a`, two with `e |> fun o => …`); none needs a closure at run time.
- NN_TRIAGE's extra probes: 3 more (`(fun z => z + 1) a` twice, `let h := fun z => …`). Also closed.
- Real closures (map, fold, function parameters, returned functions): the book survey counts 83 programs that need them
  among other things, 1 that needs nothing else (FEATURE_BLOCKERS row 17).

## `where` and local definitions (not done; estimate, nothing built)
None of the 13 needs them. NN_TRIAGE row 5 has 8 programs. A `where h …` whose body uses only its own parameters can move
in front of its def as an ordinary def. It needs a stage that moves words backwards, a check that no captured name occurs,
and Lean's rule for a local name that hides a global one. Guess: about the size of this stage (20–30 KB, 2–3 days). A
`where` that captures parameters needs them added to every call; more than that.

## Gaps on c20cb515 found on the way (nano accepts, Lean rejects)
Closed by keep_round1_strictgaps: a pattern variable or `let` that Lean types as a `Nat` (`match <literal> with | p => …`,
`let v1 := 7; let v2 := a >>> 48; v1`), defs named like a core constant (`def id`). Handed to it: match arms with an inner
`match` or pair `let` in value position compared with a numeral (the reason for `flat`; equations keep the stricter rule).
No accepted program whose value differs from Lean's was found.

## Checks
`fun_probe.py` (main_checks `fuzz_lean`): fixed texts, and literal-only operands in every position the rewrite touches,
against Lean's verdict and `#eval`. `feat_fuzz.py`, feature `fun`. `terms.py` reads fun_probe's texts and compares nano's
term with Lean's. `kw_probe.py` rejects `fun`, `λ`, `rfl` as names.

## Numbers

| | c20cb515 | branch on it | strictgaps b05e1272 | merged |
|---|--:|--:|--:|--:|
| defs of C | 437 | 457 | 462 | 482 |
| B2.bin (self_S, RISC-V) | 782,248 | 809,380 (+27,132) | 760,436 | 784,652 (+24,216) |
| self_X (C + the x86-64 back end, RISC-V; limit 1,048,576) | 879,612 | 906,744 | – | 870,132 |
| cold `lake build Joint JointLean`, 4 cores, idle machine | 474 s | 481 s | – | – |

- Largest parts (before the merge): rewrite loop `t126` 8.6 KB, equation header `t121` 3.0 KB, scan `t123` 2.1 KB, `flat`
  (`t131`) 1.7 KB, constructor names (`t124`, `t125`) 1.7 KB, repeated names (`t122`) 1.0 KB.
- `SrcFacts.noFun` (C's own text has no `fun`) adds about 110 s of kernel time to SrcFacts, outside the Joint build.
- bridge/lakefile.toml lists Nano modules by hand: a new spec file must be added there (`FunSpec` is).
- Probe set on the merge: 525 programs, 410 accepted (strictgaps 408: p168, p169 gained), 0 lost, 0 violations, 0 miscompiles.
- terms (full, on the merge): 14,176 defs, 13,106 the same term as Lean's, 1,070 equal by proof, 0 different; every line of the baseline that
  allowed a program Lean rejects is gone (strictgaps closes them).
- Fuzz on the merge: 470 programs (`fun` 350, `match` 60, `fuel` 60) and 196 mutants, 0 findings (179 of these texts also on ARM and x86-64).
