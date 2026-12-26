# FE-MATCH: wider scalar `match` forms (FEATURE_BLOCKERS row 15)

Branch `keep_round1_fematch`, base `keep_round1_final-green` @ 52b8f82f.

## What landed

All of it is in the match desugaring stage (`C.t10`, Nano/Lexer/Dsg.lean; specification `DsSpec.ds`,
Nano/Lexer/DsSpec.lean; proofs DsSound.lean and DsTok.lean). The parser, the type check and the code generators are
not touched: the new forms become token sequences the parser already read.

1. **Or-patterns of literals**: `| 3 | 7 | 9 => e`.
   Becomes `if (if μ == 3 then μ else if μ == 7 then μ else 9) == μ then e`. The inner `if` is μ exactly when μ is
   one of the literals. Every literal of an or-pattern counts in the redundancy check.
2. **Two scrutinees**: `match E , F with | 3 , 7 => a | 3 , _ => b | _ , 7 => c | _ , _ => d`.
   Becomes `let μ := E; let μ' := F; if (if μ == 3 then (if μ' == 7 then 1 else 0) else 0) == 1 then a else
   if μ == 3 then b else if μ' == 7 then c else d` (μ' is the identifier `$$`, which no Lean text can spell). The two
   tests are two comparisons because Lean types each scrutinee on its own: in `match 5 - 7 , b with` the first is the
   Nat 0. The first version, `((μ ^^^ 3) ||| (μ' ^^^ 7)) == 0`, was one operator tree, so `5 - 7` became a UInt64 and
   nano took the other arm. Such a match is now rejected, as with one scrutinee; `match 7 , b with` is accepted. A pattern is a literal or
   `_`; the catch-all arm is `_ , _`. The scrutinees may contain parentheses and calls with commas inside
   parentheses.
3. **Redundant arms of a two-scrutinee match are rejected, as Lean does**: an arm that an earlier arm of the same
   match covers (same first literal with `_`, `_` with the same second literal, the same pair). `DsSpec.addArm2`.
4. **`match` / `with` as an arm's variable name are rejected** (`| with => e`, `| ( x , match ) => e`): Lean
   rejects them, nano accepted them on green. `DsSpec.armCode`.

Already accepted on green, with Lean's output (now also in the probe): `match (a) with`, `match (a + 1) with`, many
literal arms before `_`, a variable arm, one-line matches, a match as a let value in parentheses or closed by `;`,
as a call argument, in a `then` branch, nested in parentheses.

First matching arm wins in both encodings (an `if` chain in arm order), which is Lean's meaning.

## Proof state

- `DsSpec` is the trusted statement of the desugaring; it is not under `Spec/`. It grew: `lits`, `orCode`, `pat1`,
  `pat2`, `armCode2`, cells 3/4/5 in `go`, `isTwo`, `key2`, `addArm2`, `addLits`, two new `dupOk` branches.
- `t10_sound` (C's desugarer returns `DsSpec.ds`) and `ds_tokWF` (the output is a token buffer) are proved for the
  whole new spec. No `sorry`, no new axiom. Headline theorems and their text are unchanged.
- `go_len` now states 9 output words per input word (was 3): a `,` between scrutinees emits 9 words. It is only
  used for a no-overflow bound.
- The link from `DsSpec` to Lean's own meaning of `match` is not a theorem (as before). It is tested:
  `Testing/nano/v2self/fuzz/match_probe.py`, in main_checks' `fuzz_lean` step.

## Tests against real Lean

`match_probe.py DIR [SEED [N]]`: about 90 fixed texts and N random one- and two-scrutinee matches with arms from a
small literal set (so redundant and non-exhaustive matches are frequent). Each text is elaborated by Lean 4.35.0-rc3
and compiled by B2 (RISC-V) and GA_arm (A64), and N_x86 when present; outputs on 9 inputs are compared with `#eval`.
It fails on: nano accepts and Lean rejects; outputs differ; a supported form is rejected.

Results: seed 20261226 N=150: 76 accepted with Lean's output, 13 narrow, 0 FAIL. Seed 7 N=400: 165 / 13 / 0.
Seed 1 N=300 (RV only): 127 / 13 / 0.

## Not done (Lean accepts, nano rejects: narrow, allowed)

- `| 0 | _ => e` and `| 0 | n => e` (a wildcard or variable inside an or-pattern).
- Variables in a two-scrutinee arm (`| p , q => p + q`, `| 0 , q => ..`).
- An or-pattern in a two-scrutinee arm (`| 0 , 0 | 1 , 1 => ..`).
- Three or more scrutinees.
- A pattern in parentheses (`| ( 0 ) => ..`).
- `match` as an operand: `( match .. ) + c`, `1 + match ..`. The desugared `( let μ := ..; if .. ) + c` is not in
  the parser's grammar; this needs a parser change, not a desugaring.
- A match as a let value closed by a newline only (no `;`, no parentheses).
- `match h : a with`.
- Tuple scrutinee `match ( a , b ) with | ( 0 , _ ) => ..`: needs structures (out of scope).
- Two-literal arms whose first literals are equal mod 2^32 and whose second literals are equal are reported as
  redundant (the pair's key uses the low four bytes of the first literal). Lean accepts such a match.

## Found on green, not fixed here

nano accepts Lean keywords as ordinary names (`let fun := a ; fun + b`, also as parameter and def names; 82
keywords probed, e.g. `fun do in at from have show Type Prop Sort by where`). Lean rejects these texts. This is in
the lexer/parser, outside this task; reported to the coordinating session. Only the match-specific part (item 4
above) is fixed here.

## Regenerated

self_S.lean, self_S_input.txt, B2.bin, B3.bin, B2.sha256, arm/B2_arm.bin (+ SHA256SUMS), native_arm/GA_arm.bin
(+ SHA256SUMS), Nano/SelfHost/Cert/*, Nano/SelfHost/SrcLink/*, Nano/Expr/CData.lean, Nano/Expr/LeanC.lean,
generated.sha256. C's source has 389 defs (was 381): t60, t61 (or-patterns), t65, t66, t64, t63, t67, t62 (two
scrutinees). Nano/Tests/SelfInPath.lean and SelfInQuiet.lean: def indices renumbered; the push-free list gains t63
and t67 (250 defs).

Touched files in the ARM closure (S5 runs ARM): Nano/Lexer/Dsg.lean, DsSpec.lean, DsSound.lean, DsTok.lean,
Nano/SelfHost/Cert/*, Nano/SelfHost/SrcLink/*.

## Checks (this box: 4 cores, 15 GB; `ROOT=1 X86=1 Testing/scripts/main_checks.sh`, 102 min, no FAIL)

| step | result |
|---|---|
| generated, spec | PASS (230 files as recorded; Spec/ matches FROZEN.sha256) |
| joint | PASS 272 s (Joint + JointLean; 8 finals on the 3 standard axioms) |
| leanchecker | PASS 1002 s (--fresh Joint, JointLean) |
| nocap, bridge, close_e2e, prelude | PASS (2 s, 262 s, 35 s, 167 s) |
| prelude_reexport | SKIP (no leanexport on this box) |
| arm (JointCloseDM) | SKIP (S5; not run here: needs ARM=1 and the DeepMind model) |
| x86 | PASS 866 s (nano_theorem_x86 path, image_check 0 mismatches) |
| rv | PASS 1344 s (nano_theorem_rv: pinned 77 axioms; leanchecker --fresh JointCloseRV) |
| root | PASS 1272 s (full root build, CLean, SelfInQuiet, SelfInPath, AuditSpace, SelfInWitness; review_axioms: 8 theorems as pinned) |
| selfhost | PASS 108 s (B3 = B2; GA_arm rebuilt = committed; cross matrix) |
| fuzz_lean | PASS 262 s (incl. match_probe on rv + arm + x86: 78 accepted with Lean's output, 13 narrow, 0 FAIL) |
| fuzz_qemu, fuzz_j, mathlib | PASS (56 s, 33 s, 147 s) |
| leanc | PASS 323 s (LeanC regenerates identically; CLean builds) |
| nk_lean | SKIP (not in this tree) |

Build time, `cd Main && rm -rf .lake/build && lake build Joint JointLean`, one run each, same box, packages warm:
base 52b8f82f 480 s wall (1647 s CPU); this branch 523 s wall (1818 s CPU): +9 % wall. Per-module times that
belong to the change: DsSound 18 s -> 30 s, DsTok 1.8 s -> 5.3 s, SrcLink 11 s -> 17 s (about +22 s CPU); the rest
of the difference is spread over unrelated modules (run-to-run noise). Root build only: Cert has 3 more Defs files.
