# FUZZ_FEATURES: independent fuzz of the round-1 syntax branches against Lean

Branch `keep_round1_fuzzfeat`, base `keep_round1_final-green` @ 52b8f82f, Lean 4.35.0-rc3, 2026-12-26. No compiler, Spec or
model change. Everything here is unproven test glue; Lean is the only oracle (no compiler source is read by the fuzzer).

## What was added

* `Testing/nano/v2self/fuzz/feat_fuzz.py DIR SEED N [FEATS] [NMUT]`. Per feature, N generated programs and NMUT mutants.
  Each program is compiled by nano (B2.bin under qemu-riscv64; GA_arm.bin under qemu-aarch64 and N_x86.bin natively when
  DIR has them), run on 6 inputs (three 64-bit words: edge values and random), and elaborated by Lean with the prelude
  inlined (`#eval m`).
  * nano rejects: counted as skipped. A feature that has not landed is not a failure.
  * nano accepts and Lean rejects: STRICT. nano accepts and an output differs from Lean's: VALUE. The compilers
    disagree on accepting: TARGETS. Any of these: exit 1, the program is shrunk and written to `DIR/findings/`.
  * With `BASE=dir` (the base compiler), a finding that the base compiler shows too is counted as pre-existing. The
    shrinker first rewrites new spellings to base ones (`$` in `m`, `have`, `->`, newline lets, ascribed lets) where
    the finding stays, so a base bug inside a program with new syntax is not blamed on the new syntax.
* Features (generators): `cmp` (`> >= <= !=`, `≠ ≤ ≥`, `&& || !`, `∧ ∨ ¬`, parenthesised conditions, unparenthesised
  precedence such as `!a < b && c`), `pipe` (`<|`, `$`, `|>`, chains, in `m`), `letnl` (newline lets, multi-line
  values, lets in branches and arms), `match` (or-patterns, 1–3 scrutinees, variables in arms, redundant arms now and
  then), `shift` (variable amounts, amounts ≥ 64), `u32` (UInt32 arithmetic, `toU32`/`toU64` when the branch prelude
  has them, else `.toUInt32`/`.toUInt64`), `asc` (ascribed lets, a few wrong types), `fuel` (wildcards, clause order,
  `_ + 1`, fuel expressions), `trivia` (comments, attributes, section / namespace), `nn` (`->`, `have`), `mix` (all in
  one program), `base` (none).
* Strictness mutants: token edits (delete, duplicate, swap, replace or insert from a pool of operators, keywords and
  punctuation) and layout edits (indentation of a line, join / break lines, glue tokens, a space inside an operator,
  `;` ↔ newline, comments, tab, CR). A mutant nano accepts is checked by Lean alone, exactly Prelude ++ text.
* `Testing/nano/v2self/fuzz/feat_branches.sh WT SEED N [BRANCH…]`: for each `origin/keep_round1_*` feature branch with a
  new tip, a worktree, the compiler built from the branch's source (B1 → B2, B3 = B2 checked, GA_arm; N_x86 through
  `test_jx86.sh` when the committed B2.bin equals the rebuilt one), then `feat_fuzz.py` with the branch's prelude.
* `main_checks.sh`: step `fuzz_feat`, opt-in (`FEAT=1`, `NF` programs per feature, default 40); SKIP otherwise, so the
  default run time is unchanged.
* Harness check: with a deliberately wrong oracle (`put` flips a bit in the Lean copy), 5 of 5 accepted programs are
  reported as VALUE.

## Result

| branch | sha | runs (UTC) | programs run | nano accepted | mismatches | strictness violations | pre-existing (base shows them too) | targets | note |
|---|---|---|--:|--:|--:|--:|--:|---|---|
| compare | 46bbd741 | 2 (03:55–04:01) | 772 | 206 | 0 | 0 | 2 | rv+arm |  |
| fepipe | 923de790 | 1 (04:03–04:03) | 653 | 173 | 0 | 0 | 1 | rv+arm+x86 |  |
| feletnl | 03894e4e | 1 (04:06–04:06) | 653 | 164 | 0 | 0 | 1 | rv+arm | committed B2.bin stale (fuzzed the one rebuilt from source) |
| fematch | 34b28c4e | 1 (04:08–04:08) | 654 | 154 | 0 | 0 | 1 | rv+arm+x86 |  |
| fefuel | 5fc4d7a1 | 2 (04:11–04:43) | 2076 | 525 | 0 | 0 | 2 | rv+arm+x86 |  |
| fetrivia | 6f1ee762 | 2 (04:15–04:47) | 2074 | 517 | 0 | 0 | 2 | rv+arm+x86 |  |
| feascribe | ab66036c | 1 (04:18–04:18) | 654 | 159 | 0 | 0 | 0 | rv+arm+x86 |  |
| varshift | 31799532 | 2 (04:21–04:56) | 2075 | 537 | 0 | 0 | 2 | rv+arm+x86 |  |
| nntriage | 33a92b90 | 2 (04:24–05:05) | 2075 | 559 | 0 | 0 | 2 | rv+arm+x86 |  |
| compare | f123d070 | 1 (04:28–04:28) | 1419 | 367 | 0 | 0 | 2 | rv+arm |  |
| fepipe | 58fcc9f8 | 1 (04:31–04:31) | 1419 | 382 | 0 | 0 | 3 | rv+arm+x86 | 1 hit first counted as new was base finding #2 inside a program that uses `$` (re-tagged) |
| feletnl | 2f0a1ea0 | 1 (04:35–04:35) | 1419 | 369 | 0 | 0 | 2 | rv+arm | committed B2.bin stale (fuzzed the one rebuilt from source) |
| fematch | 098bb77e | 1 (04:38–04:38) | 1419 | 355 | 0 | 0 | 2 | rv+arm+x86 |  |
| feascribe | 2212ea01 | 1 (04:51–04:51) | 1425 | 382 | 0 | 0 | 1 | rv+arm+x86 |  |
| uint32 | ba0650a4 | 1 (05:01–05:01) | 1421 | 365 | 0 | 0 | 1 | rv+arm+x86 |  |
| feletnl | a98a9e3a | 1 (05:10–05:10) | 1423 | 388 | 0 | 0 | 1 | rv+arm+x86 |  |
| **total** | | 21 | 21631 | 5602 | 0 | 0 | 25 | | |

"programs run" = generated + mutants; "nano accepted" = those that went through the Lean comparison (all targets, 6
inputs each). A row with several runs used a different seed each time.

**No value mismatch and no strictness violation that is specific to the new syntax, on any branch tip fuzzed.**

Limits of that statement:
* Only what nano accepted was compared. Share of generated feature programs the feature's own branch accepted, last
  sweep: cmp 29/60 (compare), pipe 39/60 (fepipe), letnl 19/60 (feletnl), match 25/60 (fematch; multi-scrutinee is
  rejected there so only or-patterns were exercised), shift 40/60 (varshift), asc 33/60 (feascribe), fuel 37/60
  (fefuel), trivia 18/60 (fetrivia), nn 48/60 (nntriage). `u32`: 0 accepted (uint32 is stage 1a, the compiler rejects
  UInt32), so UInt32 code was **not** tested on qemu. `mix`: 0 accepted on every branch (no branch has all features).
* About 30 % of the generated programs are not Lean-valid (mostly a literal next to a shift, which Lean types as Nat);
  nano rejected them too, apart from the base gaps below.
* compare: RV + ARM only. `native_x86/test_jx86.sh` fails there with "B2 rejects self_X" (46bbd741, f123d070); it
  passes on base and on the other branches. feletnl 03894e4e and 2f0a1ea0: the committed B2.bin was not the one the
  source builds (the rebuilt one was fuzzed); a98a9e3a is consistent.
* The first sweep (seed 101) ran before the generators were aligned with what fefuel, fetrivia and feascribe accept;
  it tested those three branches with base-form programs only.

## Findings: 3 pre-existing strictness gaps on base (52b8f82f), none from the new syntax

nano accepts, Lean rejects; base syntax only; each also shows on the branches that inherit base. Sent to the
coordinating session when found. All are literal-defaulting cases NumSpec does not model. Each program below ends with
`def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))`.

1. A literal-only `match` discriminant is a Nat in Lean, so a variable arm is a Nat (`Type mismatch: p has type Nat`):

       def g (a b c : UInt64) : UInt64 := match 31 with
         | 5 => a
         | p => p

   Also `let v := 3; match v with | 2 => a | _ => v`.
2. A let-bound literal as the right operand of an operator whose left operand is a shift (`HAdd UInt64 Nat`):

       def g (a b c : UInt64) : UInt64 := let v := 0; a >>> 8 + v

   Also `(a >>> 8) + v`, `a <<< 1 + v`. The mirrored `v + (a >>> 8)` is rejected by both; `a * 2 + v` is accepted by both.
3. A shift in a later let value makes Lean default the earlier pending literal (`v1 has type Nat`):

       def g (a b c : UInt64) : UInt64 :=
         let v1 := 64;
         let v2 := b >>> 9;
         v1

   Also with `let v2 := (if b < a then b >>> 1 else a);`. With `let v2 := b + 9;` both accept.

One hit on fepipe 58fcc9f8 was first counted as new: it was gap 2 inside a program whose `m` uses `$`. The shrinker
now rewrites new spellings away before asking the base compiler.

## How to rerun

    Testing/nano/v2self/fuzz/feat_branches.sh /tmp/wt 1 60            # all feature branches with a new tip
    Testing/nano/v2self/fuzz/feat_branches.sh /tmp/wt 2 60 fematch    # one branch
    FEAT=1 NF=40 Testing/scripts/main_checks.sh                       # on a checkout, after the selfhost step

Needs Lean (elan), leanc, riscv64 / aarch64 gcc, qemu-riscv64, qemu-aarch64. On green the opt-in step fails while the
three base gaps are open and the seed hits one (it has no base to compare with).
