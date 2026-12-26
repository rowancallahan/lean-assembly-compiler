# TERM_CHECK: is the term nano says a program means the term Lean makes of it?

Branch `keep_round1_termcheck`, base `keep_round1_final-green` @ 8b69e155, Lean 4.35.0-rc3, 2026-12-26. Test glue only: no
compiler source, `Spec/`, model or headline change.

For a source text, `ExprSpec.emitXs` gives the Lean term nano says each def means; the headline theorem is about that term.
That Lean's elaborator makes the same term of the same text is not proved. This check tests it, def by def, type and value.

    python3 Testing/nano/expr/terms.py fast|full [OUTDIR]        (main_checks step `terms`; TERMS=full for the full mode)

## 1. Result

**No difference in meaning was found.** Full mode, 1810 programs that both sides accept, 8681 defs:

| set | programs | nano rejects | Lean rejects | compared | defs | same term | other form, proved equal | different |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| examples | 9 | 0 | 0 | 9 | 22 | 22 | 0 | 0 |
| kernels | 28 | 0 | 0 | 28 | 206 | 205 | 1 | 0 |
| kernels, natural spelling | 14 | 11 | 0 | 3 | 10 | 10 | 0 | 0 |
| probes (507 with the 9 examples) | 498 | 141 | 0 | 357 | 918 | 906 | 12 | 0 |
| hand probes (`fuzz/feat_hand`) | 478 | 353 | 0 | 125 | 594 | 589 | 5 | 0 |
| known gaps (`base_gaps.txt`) | 12 | 0 | 12 | 0 | 0 | 0 | 0 | 0 |
| fuzz, `nanogen.py` (what qfuzz runs) | 1500 | 869 | 5 | 626 | 2570 | 2570 | 0 | 0 |
| fuzz, `feat_fuzz.py`, 12 features | 1200 | 706 | 3 | 491 | 2702 | 2474 | 228 | 0 |
| mutants of those | 1200 | 1031 | 0 | 169 | 925 | 859 | 66 | 0 |
| E (the emitter written in nano) | 1 | 0 | 0 | 1 | 346 | 346 | 0 | 0 |
| C (the compiler) | 1 | 0 | 0 | 1 | 388 | 388 | 0 | 0 |
| total | 4941 | 3111 | 20 | 1810 | 8681 | 8369 | 312 | 0 |

The tool could handle every def. No case of the old "literal typing" kind (EXPR.md §8) is left.

* **312 defs have another form, all from `match` on a number.** Green rewrites `match E with | 3 => a | _ => b` to
  `let y := E; if y == 3 then a else b`; Lean makes `dite (E = 3) .. ..`. So on green today nano's term is already only
  equal to Lean's, not the same, for every def with such a `match`. For each of the 312 the tool has Lean prove
  `∀ args, Lean's term = nano's term`, checked by Lean's kernel: 69 by unfolding `let`s, 243 with one lemma
  (`termCheckLit`: the `dite` equals the `ite`). Consequence for `Main/JointLean.lean`: `FrontEndOk` cannot hold for a
  program with a literal `match`, because its normal form `normF` does not identify `dite` and `ite`.
* **20 programs nano accepts and Lean rejects.** 12 are the known gaps and 3 are of the same numeral kind (being fixed on
  another branch). **5 are a gap that is not in `base_gaps.txt`:** `noNilLet` rejects only the literal form `let t := []`.
  `let t := (if 1 == 1 then [] else []); put [] 1` and `let t := (let j := 1; []); put [] 1` are compiled by B2; Lean
  rejects both, since nothing fixes the element type of `[]`. No wrong output is involved. Not fixed here.
* `emitXs` and the compiler B2 were run once on all 4941 texts. B2 never accepts a text that `emitXs` rejects. It rejects
  34 that `emitXs` accepts, which is the safe direction.

## 2. What the normaliser does, and what is trusted

Steps on Lean's side (`lean_expr.lean`, one copy; `terms_main.lean`):
1. A recursive def (a fuel loop) is read from the right side of Lean's own theorem `f.eq_def`, not from its compiled
   `brecOn` value. A non-recursive def is read from its value.
2. Every matcher (`match_1`, ..) is replaced by its definition, then `(fun x => b) a` is reduced. This gives `Nat.casesOn`
   for the loops, `Prod.casesOn` for pairs, `dite` for literals.
3. Binder names and editor notes (`mdata`) are dropped. The program's own names lose a `namespace` or `private` prefix, one
   to one.

Everything else is compared exactly: `let`s, literals and their types, instances, `ite` and its `Decidable` term, universe
levels. Instances are not unfolded.

**Steps 1 and 2 need not be trusted.** For each def Lean's kernel also checks the theorem `∀ args, f args = normal form`. A
normaliser that turned one meaning into another would be reported as `kernel`. The kernel check has a work limit. It was
reached for 12 of the 8681 defs (10 in C, 2 in the fuzz); for those the normaliser is trusted. C is also covered by `C_lean`.

Trusted: Lean's front end and kernel; `ofExpr`, 20 lines that copy a Lean term into nano's term type (it fails on anything
outside the fragment); that both sides use the same `Prelude.lean`; the script.

**It catches real differences** (all run in the step, except the last two, done by hand):
* Every one-place change of Lean's raw term, before the normaliser: operands swapped, other operator, other literal,
  branches swapped, comparison swapped, arguments swapped, other variable, `let` changed. 61,398 of 61,398 caught
  (fast mode 11,691). Changes that change nothing (another name for the same value, by the kernel) do not count as misses.
* Self-test: Lean gets each program with one operator, comparison or number changed, nano the original. 604 changed
  programs, 604 reported. In 4 the change is in an unused `let`, and the tool says so (equal by proof).
* A wrong emitter (operands of every operator swapped in a scratch copy of `ExprSpec`): 1457 new differences, exit 1.
* A wrong normaliser (`-` turned into `+`): reported as `kernel`.

## 3. The step

`terms` in main_checks runs the self-test, then the fast mode (1333 programs). It fails on a difference, a rejection by
Lean, or a def outside the fragment that is not a line of `Testing/nano/expr/terms_baseline.txt` (keyed by the text and
both terms); on fewer programs or equal defs than the floors in that file; on a missed mutation. The fuzz seed is fixed.

| | time, 4 cores |
|---|--:|
| the step (self-test, then fast) | 57 s |
| full | 3 min 5 s, about 2.3 GB for each of C and E |

main_checks on this branch, defaults: every step that ran passed except `fuzz_lean`, which failed because the work directory
held an old `N_x86.bin` from an earlier run (the script picks it up when it is there). Its six programs were run again by
hand in a fresh directory: all pass. Not run: arm, x86, rv, root, fuzz_feat, kernels, probes (opt-in), prelude_reexport
(no `leanexport`), nk_lean.

When a new feature lands, expect new lines. Read them, then `UPDATE_BASELINE=1 terms.py full`.

## 4. Features that rewrite the source: two ways

Measured with this tool on builds of the feature branches:

| feature | nano's term | Lean's term | today's verdict |
|---|---|---|---|
| `a > b` | `(a ^^^ M) < (b ^^^ M)` | `GT.gt a b` | different, no proof tried |
| `a <= b`, `a >= b`, `a != b` | `(if .. then 0 else 1) == 1` | `LE.le`, `GE.ge`, `bne` | different |
| `&&`, `\|\|`, `!` | nested 0/1 `if`s | `and`, `or`, `not` of `decide ..` | different |
| `let x : UInt64 := E` | `E \|\|\| 0` | `E` | different |
| `<\|`, `$`, `\|>` | `f (x)` | `f (x)` | **the same**: Lean's macros vanish too |
| `\| 3 \| 7 => a`, two scrutinees | an extra `if`, or `^^^` / `\|\|\|` tests | nested `dite` | different |

**A: the check knows the rewrites.** One lemma per rewrite, used as `termCheckLit` is now. All forms in the first four rows
were proved in a prototype: `xorM_lt` (4 lines, already in `DsSpec` on the compare branch), `UInt64.or_zero` (in core), and
case splits. Or-patterns need a similar lemma, not written.
* Cost: about 10–40 lines per feature, in the tool only. No compiler or theorem change.
* Trust: the headline still speaks about the rewritten term, so its reader must believe the rewrite in `DsSpec.ds`. That
  definition grows by each branch (compare about 190 lines, or-patterns about 130, ascription about 35, pipes 133). The
  proof that rewritten = Lean's exists only for programs that were checked. `FrontEndOk` stays false for them.

**B: `emitXs` emits Lean's term, and a proof shows the rewritten program computes it.** The compiler can stay as it is: let
the desugar spec also leave marks (which `if` came from `>`, which `||| 0` from an ascription), as the emitter already takes
`let` forms from the tokens (`sideLets`), and let `emit` print Lean's form at a mark.
* Cost per feature (estimates; for scale, adding `^^^ / %` changed about 350 lines in 17 files and a new `==` instance 337
  in 37): marks and "erasing them gives `ds`", 100–300 lines; `emit` and `Correct.lean`; then the bridge, which must know
  each new constant. Ascription: about 300, no new constant. Comparisons: 1500–2500, about ten new constants (`GT.gt`,
  `LE.le`, `GE.ge`, `bne`, `and`, `or`, `not`, `decide`, ..), and the pinned prelude must be exported again. Literal
  `match`: 1000–2000, because `dite` puts a proof variable in scope, which no bridge lemma handles now. Pipes: 0.
* Trust: `emit` grows by about 100–200 lines, but they are exactly what this check compares with Lean. The rewrites leave
  the list of things to believe, since the theorem covers them for all programs. `PreludeOk` covers a larger prelude.

**Recommendation: B is the right end state, but start with A.** A is small, is needed anyway to land the branches with this step
green, and its lemmas are the core of B's proofs. Then do B in this order: ascription (cheap, tries out the marks),
comparisons, `match`. Do `match` even if no new feature lands, because it is on green now. Pipes need nothing.
