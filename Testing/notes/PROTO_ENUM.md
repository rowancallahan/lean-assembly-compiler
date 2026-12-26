# PROTO_ENUM: tag-only enums (FEATURE_BLOCKERS #4, DECISIONS_TYPES (b) option B1) — prototype, STOPPED before the compiler

Branch `keep_round1_protoenum` from `keep_round1_final-green` @ 52b8f82f, 2026-12-26. **Not for merge** (D2/D3 unanswered).

## Status in one paragraph
What exists is a **reference specification** (`EnumSpec.emitXsE`, executable Lean) of enums lowered to `UInt64` tags,
checked against real Lean (98 probes, 3,900 fuzz mutants, no "nano accepts, Lean rejects", no meaning difference), and a
proof that it changes nothing for a text without `inductive`. **No stage of the compiler C implements it**: C's source,
`B2.bin`, the three fixpoints, `Sem`, `ParSpec`, `emitXs`, Gen, the back ends and every headline are byte-identical to
green. I stopped there for two reasons, both below: the brief's route ("lower in the front end, then today's typing")
is unsound as written and needed a typing rule first; and the real implementation is five proved pieces, not one.

## Why "lower to UInt64 in the front end" alone is not honest
After lowering, `Color` is `UInt64` for nano's type checker (`ParSpec`). So `Color.red + 1`, `code 5`, a `Size` passed as
a `Color`, `match c with | .red => 1 | 5 => 2 | _ => 3` all type-check in nano; Lean rejects each. That breaks the
subset rule (ROADMAP: nano accepts ⇒ Lean accepts, same meaning), and with it the reading of the headline: the emitted
`m` would be a program Lean never gave a meaning to. It also breaks the lowering itself: the last constructor arm
becomes `| _ =>`, which is Lean's meaning only if the scrutinee really is one of the n tags.
So nominal typing is required. Two ways:
* **(taken here) views.** Enum k is well typed iff the program still parses with k alone made abstract (its type `Buf`,
  its constructors `bnew`, a match on it `match bsize (scrutinee) with`), and the all-`UInt64` lowering parses. An enum
  value meeting a `UInt64`, a numeral, another enum, an operator, `==`, `<`, a shift or a fuel slot fails in view k; meeting
  a real `Buf` fails in the all-`UInt64` view. n + 1 runs of the existing parser; `ParSpec`, `Par1`, `ParInv*` unchanged.
  Not proved equal to Lean's typing (nothing in nano is); argument: every `ParSpec` check is an equality or `isU` test on
  shapes, and two shapes that differ in an enum leaf differ in one of the views.
* **(alternative) a new `Sh.en k` leaf in `ParSpec`.** The direct statement. Touches every match on `Sh` (`width`,
  `shTy`, `tyShape`, `R`), `Par1` and the `ParInv*`/`NumP*` proofs: DECISIONS_TYPES guessed 1–2 agent-weeks. Needed
  anyway once structures hold enums; the views can be replaced by it later without changing accepted programs.

## What the prototype is (all new files)
| file | contents |
|---|---|
| `Nano/Enum/EnumSpec.lean` (spec, 368 lines) | `stepE`/`lexE` (lexer + dot: `Color.red`, `.red`; layout view), `lower vw` (token words → today's token words), `emitWs` (= `emitXs` from the words on), `emitXsE`; 12 `#guard`s |
| `Nano/Enum/EnumCons.lean` (proof, 197 lines) | `lower_noInd`, `emitXsE_noInd`; `EnumSpec.emitXs_eq` is in the spec file |
| `Testing/nano/enum/` | `enum_probe.py` (98 probes vs Lean), `enum_fuzz.py` (mutation fuzz vs Lean), `enum_run.lean`, `roots.lean` (test glue) |
| `lakefile.toml`, `bridge/lakefile.toml` | globs only (`Nano.Enum.+`; bridge: the two modules, so the tests run without the Sail model) |

Language accepted: `inductive N where | c … [deriving BEq, DecidableEq, Repr]` between defs; `N` as a type anywhere a
type goes (parameters, results, tuples, loop states); `N.c` as a term; `match e with | .c => … | N.c => … | _ => …`
with every constructor once or a final `| _ =>`.
Lowering: the declaration becomes `def N$c : UInt64 := i` per constructor (`$`: unspellable, as Ds's `μ`); `N` becomes
`UInt64`; `N.c` becomes `( N$c )` (a call of the constant, so `NumSpec` sees a typed value, not a numeral that Lean
would default; parenthesised so it can never be read as a binder); arms become `| i =>`, the arm of the last missing
constructor `| _ =>`. `DsSpec.ds` then builds the `if μ == i` chain as for a scalar match and already rejects an open
match (missing constructor) and an arm after the closing one. Emitted Exprs are today's forms only (`ite`, `==` on
`UInt64`, constants): **no new J kind, no bridge or prelude change, back ends untouched** (D2's B1, as recommended).
D3 (projections) does not arise for enums.
Narrower than Lean on purpose: `where` required; no fields; no `==`/`<` on enum values (so `deriving` is accepted but
useless); `.c` only as a pattern (as a term Lean needs an expected type and sometimes postpones); no variable, tuple or
or-pattern in an enum match; `.c` rejected when two enums have a `c`; constructor names small letters/digits/`_`;
a parenthesised match as an operand (existing `NumSpec` rule); doc comment / `private` before `inductive`.

## Proved (3 standard axioms, no sorry / native_decide)
* `emitXs_eq`: `ExprSpec.emitXs src` = `emitWs (lexAll src) (layOk src)` (so `emitWs` is the same checks, by `rfl`).
* `lower_noInd`: words without the identifier `inductive` that `lower none` accepts have 0 enums and come back unchanged.
* `emitXsE_noInd`: if `emitXsE` accepts such a text, its Exprs are `emitWs` of the lexer's words.
Not proved: `lexE` = `lexAll` on a text without `.` (needs "`LexSpec.step`'s rest is a suffix", not in the tree); that
`emitXsE` accepts every enum-free text `emitXs` accepts; anything about C (there is no code to prove).

## Tested against Lean 4.35.0-rc3 (plain `lean`, Prelude inlined, `#eval m` on 4 inputs)
* `enum_probe.py`: 98 probes: 27 accepted (Lean accepts the text, Lean accepts the lowered text, same outputs), 56
  rejected by both, 15 narrow. PASS. Also compares `EnumSpec.leanRoots` with Lean's root names.
* `enum_fuzz.py`: seeds 1, 2, 3 (800 each) and 20261226 (1,500): 357 mutants accepted, all accepted by Lean with equal
  outputs; 30 narrow. PASS.
* Found by the fuzz and fixed: `| 0, c, Size.small, a =>` in a fuel def lowered to a binder named `Size$small` (GAP).
  Constructor terms are now parenthesised; binder positions (`let`, parameters, arms, def names) have probes.
* The lowered program is run only through Lean (`#eval` of the rendered text). It was **not** run through B2 or `Sem`:
  B2 cannot lex `$` names, and no qemu here.

## What would be trusted that is not today (if this were wired into the headline)
1. **`lower`** (D2): the Lean term for an enum program is the Lean term of its lowering. Nothing in the kernel connects
   `Color` to `UInt64` tags; `nano_theorem`'s "main denotes out" would be about the lowered `m`. Evidence is tests only.
   Because the lowering is text → text in today's language, it can be checked per program by Lean itself (`#eval`
   both, or prove `m = m'`); that is what the probes do. Under B2 (real `inductive`, later) this item disappears.
2. **Typing by views**: an informal argument plus the fuzz.
3. **Two lists tied to the toolchain**: `leanRoots` (261 capitalised root names of `Init` + 5; an enum may not use
   them) and `ctorBad` (9 words). Both regenerated and compared by the probe; they change with Lean.
4. **`stepE`** (dot rule) and the **layout view** (declaration blanked, `.` read as `_`): Lean checks no column inside an
   `inductive`; I did not find a counterexample, but only ~6 probes exercise layout.
Unchanged trust: `ParSpec`, `NumSpec`, `DsSpec`, `emitXs`'s checks, `PreludeOk`, Spec/.

## Owner approvals needed before any merge
* **D2** for enums: accept item 1 (emitter-side translation, no `inductive` in the emitted stream) as stage 1?
* **Typing rule**: views (cheap, odd to read) or `Sh.en` (direct, 1–2 weeks)?
* **Name rule**: toolchain-pinned lists (`leanRoots`, `ctorBad`) in a trusted spec, or the stricter `nsName` shape
  (`Color1`) that is already used for scope names?
* **D7**: this changes `LexSpec`, `LaySpec`, `DsSpec.LexesD`/`emitXs` (statement-level, not frozen).
* Whether `==` on enums is wanted in stage 1 (needs the operand type at the comparison: only with `Sh.en`).

## Not done: the implementation (each with its proof, as existing syntax has)
1. Lexer: token(s) for the dot in `LexSpec.step`, `Lex2.lean` (`s9`), `Lex2Sound`, `MainTokWF`, `ParSpec.okTag`.
2. Layout: `LaySpec` must skip an `inductive` block and read `N.c` as one name; `Lay.lean`, `LaySound*` (an equality proof).
3. A lowering stage in nano (`go` as `e*` functions, state on buffers), its soundness against `EnumSpec.lower`, `TokWF`.
4. Driver: `mC` runs the parser once per view; `TopOn`, `Sem`, `SemSelf`, `pOf`/`emitXs` take the new chain.
5. Regenerate `self_S`, certificates, `B2`/`GA_arm`/`N_x86`, fixpoints; widen `fuzz_syntax`/`lean_check` to enums.
Guess: 2–3 agent-weeks with views, +1–2 with `Sh.en`. Cost per use: one CALL per constructor term (a constant def),
n defs per enum against the 511-def limit.

## Side finding on green (not fixed here)
`def flip (a : UInt64) : UInt64 := a + 1` + a main is accepted by `emitXs`'s chain; Lean rejects it (`flip` has already
been declared). Def names are checked against `ExprSpec.reserved` only, not against Lean's root names. Same class as
`leanRoots` above; a lower-case list would be needed (or the rule "programs live in a namespace").

## Checks run here (container without qemu, cross compilers, Kraken, leanexport)
| check | result |
|---|---|
| `Testing/scripts/spec_check.sh` | PASS (Spec/ = FROZEN.sha256, 16 files) |
| `Testing/scripts/generated.py --check` | PASS (222 inputs/outputs as recorded: C's sources and generated files untouched) |
| root `lake build Nano.Enum.EnumCons` (with `../deps/sail-riscv-lean-435`) | PASS (14 modules, 18 s) |
| bridge: standalone `lake build` (NanoExpr + BridgeReal, with the two new globs) | PASS (802 jobs, 14 m 23 s cold, 4 cores) |
| Main: `lake build Joint JointLean` | PASS (962 jobs, 6 m 50 s; axiom print and leanchecker steps of main_checks not run) |
| `enum_probe.py`, `enum_fuzz.py` | PASS (numbers above) |
| `main_checks.sh` ROOT=1 X86=1, selfhost gate, qfuzz, ARM/x86 builds | **not run**: no qemu / cross gcc / Kraken here. `git diff 52b8f82f --stat` is new files plus two lakefile glob lines, so no existing module, generated file or binary input changes; ARM-closure files touched: none |
Build time: unchanged for existing targets (two new modules, ~3 s).
