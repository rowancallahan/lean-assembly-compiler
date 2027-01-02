# KERNELS: small user-style programs through nano (probe)

Branch `keep_round1_kernels`, base `keep_round1_final-green` @ 52b8f82f. 2026-12-26. No compiler, proof or Spec change.
Files: `Testing/programs/kernels/` (28 kernels, 14 natural spellings, `ref.py`, `run_kernels.py`, README).
Run: `python3 Testing/programs/kernels/run_kernels.py` (≈25 s), or `KERNELS=1 Testing/scripts/main_checks.sh` (step `kernels`).

## Result

**No miscompile.** 28 of 28 kernels compile (B2, GA_arm, JX86). 171 cases: RISC-V (`qemu-riscv64`) = AArch64
(`qemu-aarch64`) = x86-64 (native) = Lean `#eval` of the same file = the committed output = an independent Python model
(`ref.py`; `zlib`/`base64`/`math` where they exist). The 2 natural spellings that B2 accepts agree too.

Not run: the `Sem` column (semrun needs the Sail dependency; not on this box). x86-64 = B2's RISC-V code through the
JX86 translator, not an x86-hosted compile. Inputs are small (≤ 300 bytes; Lean's `Buf` is a list).

| program | compiles | = Lean (rv, arm, x86) | cases | feature it wanted (FEATURE_BLOCKERS row) |
|---|---|---|--:|---|
| adler32 | yes | yes | 5 | none |
| fletcher16 | yes | yes | 5 | none |
| crc32 (bitwise) | yes | yes | 5 | #12 UInt32 (kept in a UInt64, no mask needed) |
| fnv1a | yes | yes | 5 | #17 `fun` / `foldl` |
| mix64 (murmur fmix64) | yes | yes | 5 | none |
| xorshift | yes | yes | 5 | none |
| splitmix | yes | yes | 5 | none |
| isqrt_dec (math lib) | yes | yes | 6 | #11 String (decimal parse / print by hand) |
| gcdlcm (math lib) | yes | yes | 6 | #11 String |
| isprime (Miller-Rabin, math lib) | yes | yes | 12 | #6 list literal (bases as a `match`), #3 `&&` |
| rle_enc | yes | yes | 5 | #3 `&&` (flush branch written twice) |
| rle_dec | yes | yes | 5 | #14 fuel expression (`c.toNat`) |
| base64 | yes | yes | 6 | #11 / #7 lookup table (alphabet as an `if` chain) |
| hexdec | yes | yes | 6 | #3 `<=` `&&`, #5 Option |
| histogram (Buf) | yes | yes | 5 | #7 `Array.replicate` (fill loop) |
| isort (Buf) | yes | yes | 6 | #14 fuel expression (`x` passed for `len' x` only), #3 |
| bsearch | yes | yes | 8 | #3 `>=` `&&`, #5 Option |
| sieve (Buf) | yes | yes | 6 | #14 fuel expression (fuel 65536 + exit test), #7, #3 `<=` |
| editdist (one Buf row, math lib) | yes | yes | 8 | #14, #3 `<=` |
| varint_dec | yes | yes | 7 | #20 variable shift (carries the multiplier 128^k) |
| varint_enc | yes | yes | 7 | #3 `<=` |
| utf8len | yes | yes | 6 | #3 `!=` |
| collatz | yes | yes | 7 | #2 Nat |
| kadane (signed bytes) | yes | yes | 7 | #8 Int (2^63-bias `max`, sign extension by hand), #12 |
| wc | yes | yes | 6 | #3 `\|\|`, #2 Bool |
| hamming (math lib) | yes | yes | 6 | none |
| rot13 | yes | yes | 5 | #3 `<=` `&&`, #11 Char |
| sumlines | yes | yes | 6 | #11 String |

## Natural spellings (`natural/`): Lean accepts all 14 and gives the expected outputs

| file | of | nano (B2) | feature (row) |
|---|---|---|---|
| adler32_newline_let | adler32 | rejected | #22 newline-separated `let` |
| utf8len_ne | utf8len | rejected | #3 `!=` |
| rot13_ranges | rot13 | rejected | #3 `<=` `&&` `\|\|` |
| bsearch_ge | bsearch | rejected | #3 `>=` `&&` |
| varint_dec_shift | varint_dec | rejected | #20 variable shift |
| rle_dec_fuel | rle_dec | rejected | #14 fuel `(rd x i).toNat` |
| fnv1a_fold | fnv1a | rejected | #17 `fun`, #6 `foldl` |
| fnv1a_out_param | fnv1a | rejected | #24 list parameter `o` in a function without `x` |
| kadane_int | kadane | rejected | #8 `Int`, `max` |
| histogram_array | histogram | rejected | #7 `Array` |
| base64_table | base64 | rejected | #11 String literal table |
| xorshift_triple | xorshift | rejected | #1 triple result |
| isprime_tuple | isprime | **accepted, = Lean** | #1 pair result, `let (d, s) :=` |
| wc_tuple | wc | **accepted, = Lean** | #1 pair result, `let (l, a) :=` |

## Evidence for FEATURE_BLOCKERS (counts = kernels of 28 that had to work around the row)

| row | kernels | what the workaround was |
|---|--:|---|
| #3 comparisons / boolean ops | 11 | `if` chains, swapped operands (`e < j` for `j > e`, `i + 8 < len x + 1` for `<=`), duplicated branches for `&&` |
| #22 newline `let` | 13 (every kernel with a `let`) | `;` after each `let` |
| #24 list parameter needs `x` | 13 | the writers `w8` (9 kernels) and `dec` (4) take `x` only because a function with a `List UInt8` parameter `o` is rejected without it. A result built from `[]` needs no `x` (`be4` in adler32, crc32) |
| #11 String / Char | 5 | decimal parse and print, character ranges, alphabet table by hand |
| #14 fuel expressions | 4 | fuel must be a numeral or `len' x`: constant fuel + exit test, or `x` passed along as a fuel source |
| #7 Array | 3 | `Buf` + fill loop (works; cost is the 16 MiB per `bnew`, not hit here: ≤ 1 live Buf per kernel) |
| #5 Option, #2 Nat/Bool, #12 UInt32/Int8 | 2 each | sentinel values, 0/1 flags, UInt64 |
| #20 variable shift, #8 Int, #17 `fun`, #6 list literal | 1 each | multiplier instead of shift count; bias compare; fuel loop; `match` table |
| no import (not a row) | 15 | `w8` / `r8` / `dec` / `num` pasted into each file; the math library is prepended by the runner |

## FEATURE_BLOCKERS statements that these probes contradict (not edited here)

- **Comments are accepted** by B2 (`--` lines, `--` after code, `/- -/`): the runner feeds the files as they are, header
  lines included; code bytes equal those of the stripped file (23 non-library kernels compared). The examples' scripts and
  `Nano/Lib/Math.lean`'s header still say "the compiler takes no comments".
- **Pair results are accepted** ("no user types"; row #1 lists `⟨a,b⟩` as open): a result type `A × B` (also
  `Buf × UInt64`), `(a, b)` as the result, `let (a, b) := f …;` and `match f … with | (a, b) => …`. Rejected (one-off
  probes): triples (also `natural/xorshift_triple`), `.1` / `.2`, a pair parameter.
- Worked without a workaround: hex and full 64-bit constants, non-tail recursion on fuel (`dec`), `x / 0 = 0`
  (gcdlcm `0 0`), a 12-arm literal `match`, multi-line `if` chains, `let` in loop bodies, shadowing `let`.

## Setup used on this box (not in the repo)
apt `qemu-user-static gcc-aarch64-linux-gnu`; Lean 4.35.0-rc3 from the GitHub release into `~/.elan`.
