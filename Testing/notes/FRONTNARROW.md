# FRONTNARROW — cheap front-end widenings (keep_round1_frontnarrow, 2026-12-05)

Source list: NANO_NARROWER.md (branch keep_round1_narrow only; ARCHIVE.md) (origin/keep_round1_narrow @ fedaeaf): Lean-valid programs B2 rejected. Rule for each
widening: Lean accepts the same programs with the same meaning; the change is below Spec/ with its proof; fuzz and
differential tests cover it; one commit per feature; a feature that turns into a multi-day proof effort is stopped and
reported. Probe: Testing/nano/v2self/fuzz/widen_probe.py (main_checks fuzz_lean step): real Lean (`#eval m` on a fixed
input) vs B2 (RISC-V) and GA_arm (native A64) under qemu; FAIL on a GAP (nano accepts what Lean rejects) or a different
output.

## 1. Hex numerals — DONE
`0x…` / `0X…` with hex digits of either case (Lean's `numberLit`, `hexNumberFn`) is the same number token as the
decimal of its value (`5` + 8 little-endian bytes), so the parser, NumSpec typing, Sem and the emitter are untouched.
* Spec: `LexSpec.step` (Nano/Lexer/Lex2Spec.lean): a digit-led word that is not all digits is a number iff `hexLit`
  (prefix `0x`/`0X`, at least one hex digit, all hex digits, value `hexN` below 2^64, as for decimals).
* C: Nano/Lexer/Lex2.lean `s33` (digit value), `s34` (digits + bound: `a ≤ 2^60 - 1` before each step, exact),
  `s35` (value), `s36` (the word); `s9`'s kind-0 branch (s4 already returns 0 for such words) emits the token.
* Proof: Lex2Sound `s33_eq`, `s34_sound`, `s35_eq`, `hexLit_allD`, `op_not48`, `hex_step`, `hex_ok`, the new case of
  `s9_sound` (soundness: what C emits is `Lexes`); `kind_spec` keeps the decimal case (`hexLit_allD`).
* Narrower than Lean (deliberate): `_` separators (`0x1_0`; done later, §5), values ≥ 2^64 (Lean wraps them for UInt64; nano keeps
  rejecting ≥ 2^64 numerals, LEAN_RULES M2), binary `0b…` / octal `0o…` (done later, §6).
* Tests: widen_probe.py (8 Lean-valid hex programs: same output as Lean on RV and A64; 4 Lean-rejected forms
  rejected; 3 narrow); fuzz_syntax renders about a third of the literals of NEW programs in hex (code bytes NEW = OLD,
  outputs = Lean's `#eval` through lean_check.py).

## 2. CR LF line ends — DONE
Lean's whitespace (`Lean.Parser.whitespace`): a carriage return is whitespace only directly before a newline; an isolated
CR is an error. nano now matches that.
* Spec: `LexSpec.step` skips `13` when the next byte is `10`; `scopeLine` (`namespace`/`section`/`end` lines) ends at a
  newline or CR LF. Layout (`LaySpec.pre`, `LaySpec.go`): CR is a blank column (no token, no position change that
  matters, as the LF that follows resets the column). `--` comments already end at the LF.
* C: Lex2 `s4` (`c == 13` → whitespace iff the next byte is 10, else 0 = reject), `s22` (scope-line end); Lay `l4`, `l9`.
* Proof: Lex2Sound `s4'`/`s4'_eq` new case, `kind`/`kind_spec` first branch, the scope-line case (`hv`, CR LF third
  disjunct); LaySound1 `l4_eq`, `pre_bnd`; LaySound `l9_eq` CR case (`Enc_sp`).
* Rejected as in Lean: a lone CR between tokens, CR before CR LF, CR CR LF. Stricter than Lean since `LaySpec.crLf`: a lone CR in a comment, where an editor may show the reader a new line.
* Tests: widen_probe.py (6 Lean-valid CR LF programs incl. layout-sensitive match arms, comments, doc comment, section
  lines, mixed LF / CR LF: same output as Lean on RV and A64; 4 Lean-rejected: rejected); fuzz_syntax renders about 30%
  of NEW programs with CR LF line ends (code bytes NEW = OLD).

## 3. Type ascription `( numeral : UInt64 )` — STOPPED (not cheap)
Lean types `(7 : UInt64) + (b <<< 3)` while `7 + (b <<< 3)` fails (`HAdd Nat UInt64`), and `f (5 : UInt64) …` in a
fuel (Nat) position fails. A lexer-level strip of the ascription is therefore unsound in both directions (GAP on the
fuel case, still narrow on the anchor case). Doing it right needs a typed-numeral token or AST anchor through ParSpec
(`pExpr`/`pBin`), NumSpec (the numeral typing that models Lean's defaulting) and the parser C stage, with the
ParInv*/NumP* soundness proofs reworked: a multi-day proof effort, so not started.

## 4. Comparison operators (`>`, `!=`, `<=`, `>=`, `&&`, `||`) — STOPPED (not cheap)
nano's conditions are `if A == B` / `if A < B` (ParSpec `pExpr`, `.ite 1|2`). `>` / `!=` are not lexer tokens today
(`>` alone lexes to 0), so each needs a new token code through Lex2Spec, LaySpec (operator class), the token-class
checks of every later stage, and a ParSpec alternative (`a > b` = `.ite 2 b a`, `a != b` = `.ite 1 a b e t`). The swap
reorders operands/branches relative to slot allocation (`nx` threading), which the ParInv invariants and the emitter
correspondence proofs assume follow source order; `&&`/`||` need nested `ite` with shared branches. Estimated
multi-day (parser stage + ParInv + bridge), so not started.

## 5. `_` digit separators — DONE (keep_round1_lexsmall, 2026-12-10)
Lean 4.35 (`Lean.Parser.takeDigitsFn`, Lean/Parser/Basic.lean): the digits of a numeral are `many (many '_' >> many1
digit)`: runs of `_` are allowed only before a digit; after a base prefix the first digit may itself follow `_`s
(`0x_1F`), and at least one digit is needed. `Lean.Syntax.decodeNatLitVal?` skips the `_`s, except that a word starting
`0_` decodes to nothing ("ill-formed syntax": `0_1` is a Lean error while `00_1`, `1_0` are fine). Checked on 44 forms
with real Lean before writing the spec.
* Spec (Nano/Lexer/Lex2Spec.lean): `radix` (base and digits of a digit-led word: `0x`/`0X` 16, `0_…` none, else 10 with the
  whole word), `sepOk` (Lean's `takeDigitsFn`, the same state `nd` = a digit is needed), `sepN` (value, `_` skipped),
  `numLit` / `numV`; they replace `hexLit` / `hexN`. `step`: a digit-led word that is not a plain decimal below 2^64 is a
  number token iff `numLit` (same token `5` + 8 bytes; value below 2^64 as before).
* C (Nano/Lexer/Lex2.lean): `s36` the base (0 = reject), `s34` the check (digits of the base, `_`, the `nd` state, the
  bound through `s39` with `s37`/`s38` = quotient/remainder of 2^64 - 1 by the base, exact), `s35` the value; `s9`'s
  kind-0 branch. One generic loop for every base, so a further base is one line in `radix`, `s36`, `s37`.
* Proof (Lex2Sound): `s39_ok` (no wrap), `s34_sound` (C's check gives `sepOk` and the bound), `s35_eq`, `s36_spec` (C's
  base and digit range = `radix`), `num_step`, `num_ok`, the kind-0 case of `s9_sound`; `kind0_notD`, `op_notD`;
  `numLit_allD` keeps `kind_spec`'s decimal case (an all-digit word of 2^64 or more is no `numLit`).
* Still rejected, as Lean: `1_`, `1_000_`, `0_1`, `0__1`, `0x1_`, `0x_`, `1_a`, `1_0e2`; narrower than Lean: values ≥ 2^64.
  `_1` and `x_1` stay names.
* Tests: widen_probe.py +25 probes (12 Lean-valid: same output as Lean on RV, A64 and, with X86=1, native x86-64 through
  N_x86; 10 Lean-rejected: rejected; 2 narrow ≥ 2^64; 1 name); fuzz_syntax renders about a third of NEW literals with
  `_` (decimal) and some hex ones with `_` (code bytes NEW = OLD, outputs = Lean's `#eval`).

## 6. Binary `0b…` / `0B…` and octal `0o…` / `0O…` numerals — DONE (keep_round1_lexsmall, 2026-12-10)
Lean's `numberFnAux`: after `0`, `b`/`B` reads binary digits, `o`/`O` octal digits, with the same `takeDigitsFn` (at least
one digit, `_` only before a digit) and `decodeNatLitVal?` (`decodeBinLitAux`, `decodeOctalLitAux`).
* Spec: two more lines in `radix` (`0b`/`0B` → base 2, `0o`/`0O` → base 8); `sepOk` / `sepN` / `numLit` unchanged (a digit
  of base `b` is a hex digit with value below `b`).
* C: `s36` returns 2 / 8 for these prefixes, `s37` has their quotients (2^64 - 1) / 2 and / 8; the loops `s34` / `s35` are
  the generic ones of §5.
* Proof: `base_props` and the base hypotheses of `s39_ok` / `s34_sound` now cover 2, 8, 10, 16; `s36_spec` has the two new
  prefixes (`finP`); `radix_allD` (a digit is none of the prefix letters).
* Rejected, as Lean: `0b`, `0b2`, `0b12`, `0b1_`, `0b1a`, `0o`, `0o8`, `0o18`, `0o7_`, `0o_`, `00o7`; narrower than Lean:
  values ≥ 2^64 (`0b1` + 64 zeros, `0o2000000000000000000000`). `b101`, `o17` stay names.
* Tests: widen_probe.py +24 probes (10 Lean-valid: same output on RV, A64, x86-64; 11 Lean-rejected: rejected; 2 narrow;
  1 name); fuzz_syntax renders about one literal in seven of NEW programs in binary or octal, some with `_`.

## 7. Trivia commands (`#eval …` lines) — NOT DONE (not lexer-level; keep_round1_lexsmall)
Asked: skip whitelisted commands that do not change the meaning of the program, e.g. `#eval`. Checked against Lean 4.35:
* `#eval e` is accepted by Lean only if `e` elaborates and its type can be shown or run: `#eval h 1` with `h` unknown is
  an error, `#eval g` (a function, no `Repr`) is an error, and a name defined later in the file is unknown at that point.
  So the validity of the line depends on name resolution and typing of `e` in the scope before it. A lexer skip would make
  nano accept programs Lean rejects (a GAP in the forbidden direction).
* The command does not end at the line end: `#eval g⏎  1` continues on the next line (the term ends at the next command
  keyword), so "skip to the newline" also changes which text belongs to the following definition.
* `example : T := e` and `open N in` have the same problem (a term to elaborate; `open` changes name resolution).

Doing it soundly means parsing and typing the term with nano's own parser (ParSpec / NumSpec, as a definition whose
value is dropped) and adding the `Repr`-able type check: parser work, not a lexer widening, so it stays with
FEATURE_BLOCKERS #23. The Spec / meaning link would not be affected (`#eval` adds no declaration), only acceptance.
Attribute names beyond `inline` / `reducible` (`specialize`, `noinline`) are lexer-level (`attrNames`, C `s16`), and Lean
accepts them on the probes tried, but each name needs its own argument that Lean accepts it on every nano definition
(see §8); not done here.

## 8. Fix (a narrowing): a repeated `reducible` in an attribute list — DONE (keep_round1_lexsmall, 2026-12-10)
Found while probing §7: Lean 4.35 rejects a second `reducible` in one attribute list ("failed to set `[reducible]`, `g` is
not currently `[semireducible]`"), while `@[inline, inline]`, `@[inline, reducible]`, `@[inline, reducible, inline]` are
fine. nano's `attrEnd` accepted any comma list of `inline` / `reducible`, so on green afd07e0a
`@[reducible, reducible] def g …` compiled (B2: 620 bytes) although Lean rejects it: a GAP against the strict-subset rule.
* Spec: `LexSpec.attrOnce` (at most one byte `b` between `@[` and `]`: of the two accepted names only `reducible` has a
  `b`, exactly one) is required by `step`'s attribute case next to `declNext`.
* C: Lex2 `s40` (counts the `b`s between `@[` and the end `s14` found), checked in `s9`'s kind-96 branch.
* Proof: Lex2Sound `s40_eq`, the kind-96 case of `s9_sound`, `kind_spec`'s statement; SrcLink `step` append lemma
  (`attrOnce` of the attribute text does not change when text is appended).
* Tests: widen_probe.py +7 probes (4 Lean-valid lists accepted with Lean's output, 3 lists with two `reducible`
  rejected by both); fuzz_syntax inserts the four forms as mutants (Lean's verdict decides).
This is the only item of this branch that makes nano accept less; it is its own commit.

## 9. Results of keep_round1_lexsmall (2026-12-10, 4 cores / 15 GB container, Lean 4.35.0-rc3)
Commits on top of green afd07e0a: e8b88455 (§5 `_`), 9b1e5ac3 (§6 `0b` / `0o`, §7 note), e14337b3 (§8 `reducible` fix).
Spec/ unchanged (spec_check: 16 files as frozen); no new axiom, no `sorry` / `native_decide`; headline statements untouched.
Hand-written Lean, afd07e0a → e14337b3: +609 −300 lines (Lex2 +29, Lex2Spec +26, Lex2Sound +247, SrcLink.lean +7;
SelfInPath / SelfInQuiet: def indices renumbered, no net change).

Probes vs real Lean (widen_probe.py, RISC-V + A64 under qemu + native x86-64 through N_x86): 79 probes, 0 FAIL
(41 accepted with Lean's output on the three targets, 33 rejected by Lean and nano, 5 narrow: values ≥ 2^64).
fuzz_syntax + lean_check (seed 20261203: 120 valid / 60 mutants; seed 7: 60 / 300): FAIL 0.

`ROOT=1 X86=1 Testing/scripts/main_checks.sh` at e14337b3: exit 0, 4492 s wall (Main/ and bridge/ built from scratch).

| step | result | time | note |
|---|---|--:|---|
| generated | PASS | 0 s | 222 inputs/outputs as recorded |
| joint | PASS | 954 s | 8 finals: propext, Classical.choice, Quot.sound |
| leanchecker | PASS | 1103 s | Joint, JointLean exit 0 |
| nocap | PASS | 2 s | |
| bridge | PASS | 405 s | BridgeReal |
| close_e2e | PASS | 32 s | 16/16 |
| arm | SKIP | – | ARM=1 not set (S5) |
| x86 | PASS | 922 s | nano_theorem_x86 std axioms, leanchecker, test_jx86 all PASS, image_check 0 mismatches |
| root | PASS | 317 s* | 8 theorems, axioms as pinned |
| selfhost | PASS | 96 s | B3 = B2, ARM fixpoints, cross matrix |
| fuzz_lean | PASS | 172 s | incl. widen_probe 79 probes on rv arm x86, 0 FAIL |
| fuzz_qemu | PASS | 47 s | |
| fuzz_j | PASS | 27 s | |
| mathlib | PASS | 114 s | 728 cases |
| leanc | PASS | 300 s | LeanC regenerates identically; CLean builds |
| nk_lean | SKIP | – | not in this tree |

\* the root targets were already built (the cold build below).
ARM-closure files touched (the `arm` step is S5's): Nano/Lexer/Lex2.lean, Lex2Spec.lean, Lex2Sound.lean, MainTokWF.lean,
Nano/SelfHost/SrcLink/SrcLink.lean (all five are also in the Joint and x86 closures, which built here).

### Cold build A/B (`lake build`, default targets, `.lake` of the repo and of ../deps/sail-riscv-lean-435 removed first)

| tree | exit | wall |
|---|---|--:|
| base afd07e0a | 0 | 2053 s |
| keep_round1_lexsmall e14337b3 | 0 | 1737 s |

Not slower. (During A a few dozen one-file `lean` probes ran next to the build; B ran alone, so part of the −15% is noise.)
