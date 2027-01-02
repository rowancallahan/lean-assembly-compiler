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
  `_ + 1`, fuel expressions), `trivia` (comments, attributes, section / namespace), `nn` (`->`, `have`), `lit`
  (literal-only operands such as `3 - 5`, `2^64-1 + 1`, `7 / 0` wherever an expression is allowed, with the forms of cmp,
  match and pipe: Lean reads them as Nat unless a UInt64 meets them; the fixed matrix of such forms is `lit_probe.py`, run by
  main_checks), `uop` (prefix `-`, `~~~`), `nam` (`UInt64.add a b`, `max a b`, `min a b`; matrix: `op_probe.py`),
  `mix` (all but `u32` and `lit` in one program), `base` (none).
  In `mix` each def, then the main def, then the trivia is drawn again until nano accepts it (up to 40 draws, the longest of
  4 accepted ones is taken): drawn once, nano accepted 1 to 3 programs of 60, since a program needs all of its defs
  accepted and no single feature was to blame (leaving one out gave at most 11 of 60).  So the programs of `mix` depend on
  the compiler (expr/terms.py, which has none, draws once).  At least half must be accepted (asserted).  Not in `mix`'s accepted programs, because nano rejects them:
  `(e : UInt64)`, named sections, a variable or an or-pattern in a multi-scrutinee arm.
* A set of which nano accepts nothing (`u32`) is printed as REJECT-ONLY: it compares no output.
* Lean runs with `-M 3000` (MB) and 300 s.  A program over the limit has no verdict and is not a pass; more than 1 % of
  them in a set (of generated + mutants) fails the run.
* Strictness mutants: token edits (delete, duplicate, swap, replace or insert from a pool of operators, keywords and
  punctuation) and layout edits (indentation of a line, join / break lines, glue tokens, a space inside an operator,
  `;` ↔ newline, comments, tab, CR). A mutant nano accepts is checked by Lean alone, exactly Prelude ++ text.
* `Testing/nano/v2self/fuzz/feat_branches.sh WT SEED N [BRANCH…]`: for each `origin/keep_round1_*` feature branch with a
  new tip, a worktree, the compiler built from the branch's source (B1 → B2, B3 = B2 checked, GA_arm; N_x86 through
  `test_jx86.sh` when the committed B2.bin equals the rebuilt one), then `feat_fuzz.py` with the branch's prelude.
* `Testing/nano/v2self/fuzz/feat_hand.py DIR FILE…` and `feat_hand/*.txt`: 469 hand-written probes (bodies of one def, or
  whole programs) with the same verdict: `cmp` 62, `lex` 72 (operators glued to names and to each other), `pipe` 50,
  `match` 32, `letnl` 40, `shift` 48, `asc` 24, `nn` 10, `fuel` 45, `trivia` 95 — plus `strict_fixed.txt` (12 probes:
  the base gaps below, closed by strictgaps; Lean rejects all of them, so nano must too). `base_gaps.txt` is for open gaps (10 probes, Dense mode below). `feat_branches.sh` runs them on every tip (from 06:00 on).
* `main_checks.sh`: step `fuzz_feat`, opt-in (`FEAT=1`, `NF` programs per feature, default 40); SKIP otherwise, so the
  default run time is unchanged.
* Harness check: with a deliberately wrong oracle (`put` flips a bit in the Lean copy), 5 of 5 accepted programs are
  reported as VALUE.

## Result

Runs 03:55–07:56 UTC; every tip listed is the last one fetched at 07:56 or an earlier one. Per-run rows: `Testing/notes/fuzz_features/results.tsv`.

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
| compare | f123d070 | 2 (04:28–05:36) | 2831 | 717 | 0 | 1 | 4 | rv+arm | 1 = a name followed by `!` (hand probes, run by hand on this tip) |
| fepipe | 58fcc9f8 | 1 (04:31–04:31) | 1419 | 382 | 0 | 0 | 3 | rv+arm+x86 | 1 hit first counted as new was base finding #2 inside a program that uses `$` (re-tagged) |
| feletnl | 2f0a1ea0 | 1 (04:35–04:35) | 1419 | 369 | 0 | 0 | 2 | rv+arm | committed B2.bin stale (fuzzed the one rebuilt from source) |
| fematch | 098bb77e | 1 (04:38–04:38) | 1419 | 355 | 0 | 0 | 2 | rv+arm+x86 |  |
| feascribe | 2212ea01 | 1 (04:51–04:51) | 1425 | 382 | 0 | 0 | 1 | rv+arm+x86 |  |
| uint32 | ba0650a4 | 1 (05:01–05:01) | 1421 | 365 | 0 | 0 | 1 | rv+arm+x86 |  |
| feletnl | a98a9e3a | 1 (05:10–05:10) | 1423 | 388 | 0 | 0 | 1 | rv+arm+x86 |  |
| fefuel | bd7a0ac8 | 2 (05:15–07:13) | 2397 | 636 | 0 | 0 | 3 | rv+arm+x86 | 1 hit re-tagged: base gap 1 inside a program with a swapped fuel clause |
| varshift | f0d88498 | 2 (05:20–07:27) | 2399 | 693 | 0 | 0 | 2 | rv+arm+x86 |  |
| uint32 | b8efcb09 | 1 (05:25–05:25) | 1425 | 359 | 0 | 0 | 1 | rv+arm+x86 |  |
| nntriage | 5759dac6 | 2 (05:30–07:32) | 2402 | 689 | 0 | 0 | 6 | rv+arm+x86 |  |
| compare | 351150fe | 1 (05:39–05:39) | 1424 | 391 | 0 | 1 | 0 | rv+arm+x86 | 1 = a name followed by `!` (hand probes, run by hand on this tip) |
| feletnl | 9777a2fe | 3 (05:45–07:51) | 3360 | 1031 | 0 | 0 | 2 | rv+arm+x86 | 2 hits re-tagged: base gap 1 inside programs with newline lets |
| fetrivia | 8a69b25d | 2 (05:50–07:18) | 2392 | 586 | 0 | 0 | 1 | rv+arm+x86 |  |
| uint32 | 7f415c93 | 1 (05:55–05:55) | 1423 | 373 | 0 | 0 | 0 | rv+arm+x86 |  |
| compare | 583ae45e | 2 (06:00–06:37) | 2730 | 685 | 0 | 0 | 2 | rv+arm+x86 |  |
| fepipe | deb0d808 | 3 (06:08–07:46) | 3848 | 1082 | 0 | 0 | 5 | rv+arm+x86 | 4 hand-probe hits re-tagged: 2 = base gap 4 (`_` as a value), 2 = my harness (entry inside a namespace; fixed) |
| fematch | 14f815cb | 2 (06:24–07:02) | 2873 | 681 | 0 | 0 | 3 | rv+arm+x86 |  |
| feascribe | a124a78c | 2 (06:30–07:22) | 2873 | 655 | 0 | 0 | 1 | rv+arm+x86 |  |
| compare | a436348b | 2 (06:42–07:41) | 2877 | 734 | 0 | 0 | 2 | rv+arm+x86 |  |
| uint32 | 1a8ecda3 | 2 (07:06–07:37) | 2870 | 459 | 0 | 0 | 0 | rv+arm+x86 |  |
| **total** | | 49 | 58336 | 15006 | 0 | 2 | 55 | | |

"programs run" = generated + mutants (+ the hand probes, from 06:00 on); "nano accepted" = those that went through the
Lean comparison (all targets; 6 inputs each, 11 for hand probes). A row with several runs used a different seed each
time. The strictness total 2 is one bug on two compare tips. "pre-existing" counts hits, not distinct bugs (4 distinct).

**Value mismatches (wrong desugar / miscompile): 0, on every tip, every target.**
**Strictness violations from the new syntax: 1 (compare f123d070 and 351150fe, fixed in 583ae45e). Pre-existing on base: 4.**

Limits of that statement:
* Only what nano accepted was compared. Share of generated feature programs the feature's own branch accepted (sweep
  with seed 102): cmp 29/60 (compare), pipe 39/60 (fepipe), letnl 19/60 (feletnl), match 25/60 (fematch), shift 40/60
  (varshift), asc 33/60 (feascribe), fuel 37/60 (fefuel), trivia 18/60 (fetrivia), nn 48/60 (nntriage). `u32`: 0
  accepted (uint32 is stage 1a: the compiler rejects UInt32), so UInt32 code was **not** tested on qemu. `mix`: 0
  accepted on every branch (no branch has all features), so feature interactions were **not** tested.
* About 30 % of the generated programs are not Lean-valid (mostly a literal next to a shift, which Lean types as Nat);
  nano rejected them too, apart from the base gaps below.
* The random mutants did not find the compare bug; a hand probe did. The mutator now glues operators to their
  neighbours, but 60 mutants per feature and run is thin for lexer bugs.
* The first sweep (seed 101) ran before the generators were aligned with what fefuel, fetrivia and feascribe accept;
  it tested those three with base-form programs only.
* Rows before 06:00 have no hand probes. compare 46bbd741 / f123d070: RV + ARM only (x86 self-host did not build
  there, see below). feletnl 03894e4e, 2f0a1ea0: the committed B2.bin was not the one the source builds (the rebuilt
  one was fuzzed); later tips are consistent.

## Finding from the new syntax (1): compare, a name followed by `!`

keep_round1_compare @ f123d070 and 351150fe: nano accepts, Lean rejects. Lean's identifiers may end in `!`, so `a!=c`
is the name `a!` followed by `=c` (`Unknown identifier a!`); nano read `a != c`.

    def g (a b c : UInt64) : UInt64 :=
      if a!=c then 1 else 2
    def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))

Same root: `if a!= c`, `if h a!=c`, `if (a!=c)`, `let v1 := a; if v1!=c`, `if!(a<b)`. Reported at once; fixed in
583ae45e ("reject a name followed by `!`"): all 338 probes then agree with Lean (`feat_hand/cmp.txt`, `lex.txt`).

## Pre-existing strictness gaps on base (52b8f82f): 4, inherited by every branch

nano accepts, Lean rejects; base syntax only. Sent to the coordinating session when found. 1–3 are literal-defaulting
cases NumSpec does not model. Each program ends with
`def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))`. All are in `feat_hand/strict_fixed.txt`. Closed by keep_round1_strictgaps (STRICT_GAPS.md).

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
4. `_` is an ordinary binder name in nano, so a later `_` refers to it; in Lean it is a hole:

       def g (_ : UInt64) : UInt64 := _
       def g (a : UInt64) : UInt64 := let _ := a; _

   Also in a fuel clause (`| 0, _, s => _`, `| n + 1, _, s => f n _ (s + 1)`); fefuel rejects the two clause forms
   but still accepts the two above.

Counting notes: one hit on fepipe 58fcc9f8 (gap 2 in a program whose `m` uses `$`) and four hand-probe hits on fepipe
deb0d808 (two = gap 4, two = my harness evaluating `m` instead of `N1.m`) were first counted as new and are re-tagged
in the table. The shrinker now rewrites new spellings to base ones before asking the base compiler.

## Other observations

* compare 46bbd741, f123d070: `native_x86/test_jx86.sh` failed with "B2 rejects self_X" (the 512-def limit); fixed in
  351150fe.
* `feat_hand` once hung on a probe with fuel 2^64 (Lean-valid, never ends): removed.

## Dense mode (2026-12-27)

`feat_fuzz.py DIR SEED N dense [NMUT]`: one short def per program, full of small literals, operators, `if`, inner `let` and
`match`, pairs, calls and pipes; the last expression tells a Nat from a UInt64.  About half of the programs are accepted.
The other modes use mostly typed operands, so a numeral that Lean makes a Nat was rare in them.
Only accepted programs go to Lean (the count of Lean-valid rejected ones is therefore always 0 here).
`NANORUN=path of run/nanorun LEAN=path of lean` run it without qemu (RISC-V only).

First finding (wave1 e5c0c5c3; c20cb515 and b05e1272 have it too), OPEN, probes in `feat_hand/base_gaps.txt`, the
neighbours Lean accepts in `feat_hand/tuplit.txt`:
`let (p, q) := (match a with | 0 => (0, 0) | _ => (1, 1)); p` is accepted; in Lean `p` is a Nat, so Lean rejects it.
In 62 hand-made programs Lean rejects the use as a UInt64 of a tuple field that is literal-only in every result branch
(`NumSpec.lw`) when the tuple comes from a `match` or a tuple `let`; a `match` with the single arm `| c =>` is fine.

Run on wave1 e5c0c5c3 (RISC-V only): 8,000 programs and 1,545 mutants, 3,917 + 374 accepted, 4 wrong accepts, 0 wrong values.
A fifth came from the structure session's dense mode.  Six and seven came after the mode got nested lets as values
(1,400 programs, 615 accepted, 10 wrong accepts, 7 of them number 5).  All seven are in wave1 e5c0c5c3, 1 to 5 also in older compilers; OPEN, and in `base_gaps.txt`:

| | program | why nano misses it (read from NumSpec, no fix tested) |
|---|---|---|
| 1 | literal tuple fields out of a `match` (above) | `letG` links slots to literals only if the value itself is a pair |
| 2 | `let p := (match a with \| 63 => (match b with \| 2 => 63 \| _ => 3) \| _ => a); b` (p unused) | `mixIte`: a literal-only then-branch that holds a match, next to a typed one |
| 3 | `let (p, q) := (a, if a < b then (match b with \| 64 => 65 \| _ => a) else 64, b); b` | `col` gives the fields of a nested tuple demand 1, so `mixIte` is not checked |
| 4 | `let p := (match 64 with \| 64 => a \| _ => b); if 5 < p then 1 else 2` | a literal-only scrutinee makes p late |
| 5 | `let p := (let q := (match b with \| 7 => a \| _ => b); q + 0); (b >>> 5) + p` | `opl` stops at a let, so `wl` does not see the `0` |
| 6 | `let p := 0; (match 3 with \| _ => p)` | not analysed; fine with a typed scrutinee or the arm `\| d =>` |
| 7 | `let (p, q) := (b, a); let t := (let d := (match p with \| 63 => b \| e => 0); d + 65); 2` | as 5, without a shift; fine if `p` is a parameter |

## How to rerun

    Testing/nano/v2self/fuzz/feat_branches.sh /tmp/wt 1 60            # all feature branches with a new tip
    Testing/nano/v2self/fuzz/feat_branches.sh /tmp/wt 2 60 fematch    # one branch
    FEAT=1 NF=40 Testing/scripts/main_checks.sh                       # on a checkout, after the selfhost step
    PRELUDE=Nano/Main/Prelude.lean python3 Testing/nano/v2self/fuzz/feat_hand.py DIR Testing/nano/v2self/fuzz/feat_hand/lex.txt
                                                                      # DIR: B2.bin shim_rv [GA_arm.bin shim_arm] [N_x86.bin shim_x86]

Needs Lean (elan), leanc, riscv64 / aarch64 gcc, qemu-riscv64, qemu-aarch64. Every finding fails the opt-in step
(it has no base to compare with).
