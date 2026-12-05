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
* Narrower than Lean (deliberate): `_` separators (`0x1_0`), values ≥ 2^64 (Lean wraps them for UInt64; nano keeps
  rejecting ≥ 2^64 numerals, LEAN_RULES M2), binary `0b…` / octal `0o…`.
* Tests: widen_probe.py (8 Lean-valid hex programs: same output as Lean on RV and A64; 4 Lean-rejected forms
  rejected; 3 narrow); fuzz_syntax renders about a third of the literals of NEW programs in hex (code bytes NEW = OLD,
  outputs = Lean's `#eval` through lean_check.py).
