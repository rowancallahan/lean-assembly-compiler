# FRONTNARROW — cheap front-end widenings (keep_round1_frontnarrow, 2026-12-05)

Source list: NANO_NARROWER.md (origin/keep_round1_narrow @ fedaeaf): Lean-valid programs B2 rejected. Rule for each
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
  rejecting ≥ 2^64 numerals, LEAN_RULES M2), binary `0b…` / octal `0o…`.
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
* Rejected as in Lean: a lone CR between tokens, CR before CR LF, CR CR LF.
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
