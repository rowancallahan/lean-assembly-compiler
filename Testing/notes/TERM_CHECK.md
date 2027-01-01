# TERM_CHECK: is the term nano says a program means the term Lean makes of it?

Branch `keep_round1_termcheck`, base `keep_round1_final-green` @ 8b69e155, Lean 4.35.0-rc3, 2026-12-26. Test glue only: no
compiler source, `Spec/`, model or headline change.

For a source text, `ExprSpec.emitXs` gives the Lean term nano says each def means; the headline theorem is about that term.
That Lean's elaborator makes the same term of the same text is not proved. This check tests it, def by def, type and value.

    python3 Testing/nano/expr/terms.py fast|full [OUTDIR]        (main_checks step `terms`; TERMS=full for the full mode)

A def passes when the two terms are the same, or when Lean's kernel accepts a proof of `∀ args, Lean's term = nano's term`.

## 1. Result

**No difference in meaning was found.** Full mode on this branch, 1945 programs that both sides accept:

| set | programs | nano rejects | Lean rejects | compared | defs | same term | equal by proof | different |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| examples | 9 | 0 | 0 | 9 | 22 | 22 | 0 | 0 |
| kernels (28) and their natural spelling (14) | 42 | 11 | 0 | 31 | 216 | 215 | 1 | 0 |
| probes (507 with the examples) | 498 | 141 | 0 | 357 | 918 | 906 | 12 | 0 |
| hand probes, and the lists of the probe scripts | 746 | 486 | 0 | 260 | 881 | 861 | 20 | 0 |
| known gaps (`base_gaps.txt`) | 12 | 0 | 12 | 0 | 0 | 0 | 0 | 0 |
| fuzz, `nanogen.py` (what qfuzz runs) | 1500 | 869 | 5 | 626 | 2570 | 2570 | 0 | 0 |
| fuzz, `feat_fuzz.py`, and mutants | 2400 | 1737 | 3 | 660 | 3627 | 3333 | 294 | 0 |
| E (the emitter written in nano), C (the compiler) | 2 | 0 | 0 | 2 | 734 | 734 | 0 | 0 |
| total | 5209 | 3244 | 20 | 1945 | 8968 | 8641 | 327 | 0 |

The same on the feature branches (each with its own `emitXs` and probe scripts, and the same fuzz programs; they start
from an older green, so they accept fewer programs):

| branch | defs | same term | equal by proof | different | self-test, pairs of forms (wrong) |
|---|--:|--:|--:|--:|--:|
| compare d6f39ae7 | 7524 | 7170 | 354 | 0 | 549 (0) |
| fematch 14f815cb | 7143 | 6823 | 320 | 0 | 285 (0) |
| fefuel bd7a0ac8 | 7082 | 6855 | 227 | 0 | not run in full |
| fepipe deb0d808 | 7593 | 7358 | 235 | 0 | not run in full |
| feascribe a124a78c | 7181 | 6842 | 339 | 0 | 229 (0) |

* **All 327 on this branch come from `match` on a number.** Green rewrites `match E with | 3 => a | _ => b` to
  `let y := E; if y == 3 then a else b`; Lean makes a `dite`. For `Main/JointLean.lean` this means that `FrontEndOk` cannot
  hold for such a program: its normal form does not identify `dite` and `ite`.
* fefuel and fepipe need no rule of their own: their new forms give exactly Lean's term.
* **20 programs nano accepts and Lean rejects.** 15 are numeral or `_` gaps that are being fixed on another branch. 5 are a
  gap this check found: `noNilLet` rejects only the literal form `let t := []`, so `let t := (if 1 == 1 then [] else []);`
  and `let t := (let j := 1; []);` are compiled, and Lean rejects them. (compare has 3 more numeral ones in its fuzz.)
* **Correction.** This note said that B2 never accepts a text that `emitXs` rejects (run once on 4941 texts). That was wrong: TRIAL-EXPORT found 538 such programs
  among 13,431 dense ones, all with a number in a pair (`let k := (b, 1); 3`). No theorem covered their code. The number rule of NUM_RULE.md refuses all 538, and the step `numrule` now
  runs both front ends on every text and fails if only the compiler accepts one (`Testing/nano/v2self/numrule/accept.py`).
  Since 2026-12-27 this is a theorem: `ExprSpec.emitXs_of_accept` (ACCEPT.md).

* **Lists that a program builds** (`::`, `++`, `[a, b]`, a returned input; since step 2 of LISTS.md). nano copies with hidden defs (`%l`, `%j` for the input, `%k`, `%a` for a built list, `%e` for `[]`) and writes `[1, 2]` as
  `put (put [] 1) 2`. The hidden defs must be exactly the defs `cpI`, `apI`, `cpB`, `apB`, `nilO` of `terms_lemmas.lean`, as for `@`; then two lemmas say what they are: a copy is `o ++ x` (`apI_eq`, `apB_eq`), a `put` is `o ++ [b]` (`put_eq`).
  Column `proved-lists`. **The proof is for lists shorter than 2^64 bytes:** the index is a `UInt64`, a longer list would be copied wrong. The input has at most 2^20 bytes.
  Mistakes that must be reported (`LISTS` in terms.py, with SABOTAGE=1): the last byte lost, the first, reversed, one byte more, elements in another order, `[7] ++ x` for `x ++ [7]`.
  **Programs with a structure, an enum, `Option`, `Bool` or `UInt8`** are not compared def by def: nano's term has pairs and numbers there. `terms_struct.py` has the proof tool show, per program and with a proof the kernel accepts, that nano's term computes Lean's `m`. terms.py prints the list of such programs.
  The step prints how many programs it proved per kind of type, and fails if a kind has fewer than 10 (2027-01-01, default set: structure 134, with a `Nat` field 15, with a `Buf` field 20, enum 41, type with fields in several
  constructors 16, `Option` 59, `Option` in a structure 18, `Bool` 22, `+ - * / %` on `Nat` 37; 44 s for all of them and the self-test). The wide sets are `enumprogs.py`, `sumprogs.py`, `structprogs.py` in the opt-in step proofgen.
  **`UInt8`: not covered.** The proof tool has no rule for `+ - * <<< ..` on `UInt8` (`Testing/trialexport/uint8.patch`, unfinished), so such a program has no theorem. The step says so in its output, and fails when the gap is closed, so that the line is not forgotten. Until then only values are compared: `lists/uint8/fuzz.py` and `machine.py` compare values with Lean.
  **Not covered:** a def by cases on a list (`| [] => .. | b :: t => ..`). It becomes a loop with other parameters, and no program of this check's sets has one that nano takes; `lists/building/rules.py` compares their values.

## 2. What the normaliser does, and what is trusted

Steps on Lean's side (`lean_expr.lean`, one copy; `terms_main.lean`):
1. A recursive def (a fuel loop) is read from the right side of Lean's own theorem `f.eq_def`, not from its compiled
   `brecOn` value. A non-recursive def is read from its value.
2. Every matcher (`match_1`, ..) is replaced by its definition, then `(fun x => b) a` is reduced. This gives `Nat.casesOn`
   for the loops, `Prod.casesOn` for pairs, `dite` for literals.
3. Binder names and editor notes (`mdata`) are dropped. The program's own names lose a `namespace` or `private` prefix, one
   to one.

Everything else is compared exactly: `let`s, literals and their types, instances, `ite` and its `Decidable` term, levels.

**Steps 1 and 2 need not be trusted:** for each def the kernel also checks `∀ args, f args = normal form`. That check has a
work limit, reached for 11 of the 8968 defs (10 in C, 1 in the fuzz); there the normaliser is trusted.

**The rules for source rewrites** are lemmas in `terms_lemmas.lean`, one line per feature in `term_rules`. Both terms are
turned into the same tree of tests, and the kernel checks the resulting proof, so a wrong rule cannot pass a def. Covered:
`match` on numbers; `> >= <= != && ! decide` and "or"; ascription (`idU_eq`: nano's def `@` is checked to be `TermCheck.idU`, the identity, and a
call of it is unfolded); or-patterns; two scrutinees (nested 0/1 tests, as `&&`). If the tests come in another order, a second tactic splits on them.

Trusted: Lean's front end and kernel; `ofExpr`, which copies a Lean term into nano's term type and fails on anything outside
the fragment; that both sides use the same `Prelude.lean`; the script. "Equal by proof" is weaker than "same term": it says
the values are equal, not that nano wrote the operations in Lean's order.

**It catches real differences:**
* Every one-place change of Lean's raw term of a def with the same term: 72,344 of 72,344 caught.
* On defs equal by proof, 8 changes of Lean's term and 8 of nano's: 5108 tried, 3999 no longer provable. For the other 1109
  the kernel proved the changed term equal too (`a == b` for `b == a`, a change in an unused `let`, 2^64 + k for k); it also
  computed both sides on 60 inputs each, with no difference.
* Self-test: Lean gets a program with one token changed, nano the original. Full: 1800 programs, 0 passed unnoticed; in 86
  the change has no effect, and the kernel proved it. Then pairs of forms: nano gets one, Lean another, for 22 conditions
  (`a > b` / `a < b`, `>=` / `>`, and / or, the mask `^^^ 2^64-1` missing on one side, or only the top bit, ..), 11 `match` and
  8 ascription forms. On compare, fematch and feascribe every pair with another meaning was reported and every pair with the
  same meaning was proved.
* Without the rule for the mask, compare has 52 differences and the step fails; without the ascription rule, feascribe has 67.
* A wrong emitter (operands of every operator swapped) gives 1457 differences; a wrong normaliser (`-` to `+`) is reported.

## 3. The step

`terms` in main_checks runs the self-test, then the fast mode. It fails on a difference without a proof, a rejection by Lean
that is not in `terms_baseline.txt`, a def outside the fragment, a missed or hidden mutation, or when a set has less than 90% of
the baseline's programs or same terms (so that it cannot pass by comparing nothing). The fuzz seed is fixed.

| | time, 4 cores |
|---|--:|
| the step (self-test, then fast) | 56 s |
| TERMS=full | about 9 min, about 2.3 GB for each of C and E |

main_checks on this branch, one run in a fresh directory: no FAIL. Passed: generated, spec, joint, leanchecker, nocap, bridge,
close_e2e, prelude, selfhost, fuzz_lean, fuzz_qemu, varshift, fuzz_j, mathlib, leanc, terms. Skipped: arm, x86, rv, root,
fuzz_feat, kernels, probes (opt-in), prelude_reexport (no `leanexport`), nk_lean.

A merged feature needs no baseline change if its differences are proved. If the step reports one without a proof, read the two
terms first; then add a lemma, never a baseline line. `UPDATE_BASELINE=1 terms.py full` refreshes the floors.

## 4. Later: emit Lean's own term (option B)

The headline still speaks about the rewritten term, so its reader must believe the rewrites in `DsSpec.ds` (compare adds about
190 lines there, or-patterns 130, ascription 35, pipes 133). The rules above show rewritten = Lean's only for programs that were
checked. B: `emitXs` emits Lean's term, and a proof shows that the rewritten program computes it. The compiler can stay as it is:
the desugar spec also leaves marks (which `if` came from `>`), as the emitter already takes `let` forms from the tokens
(`sideLets`), and `emit` prints Lean's form at a mark.
* Cost (estimates; for scale, adding `^^^ / %` changed about 350 lines in 17 files): ascription about 300 lines, no new
  constant; comparisons 1500–2500, about ten new constants in the bridge and a new export of the pinned prelude; literal
  `match` 1000–2000, because `dite` puts a proof variable in scope; pipes and fuel spellings 0.
* Trust: `emit` grows by about 100–200 lines, which this check compares with Lean. The rewrites become proved for all programs.
* Order: ascription, comparisons, `match`. The lemmas in `terms_lemmas.lean` are the core of those proofs.
