# Step 4 of `Nat`: `+ - * / %`
Branch `keep_round1_nat4`, on MEMORY-SHARE's batch d4be48ae2. **State 2027-01-01: on Lean 4.37; all proofs adapted for the three processors on Lean 4.35, on 4.37 the machine-independent theorems build and the processors are being built; not gated. Every changed line: NAT_STATEMENTS.md (the owner has not yet answered on its sections 2 to 5).**
The stop: NAT_HEADLINE.md on keep_round1_attacks (owner's decision: wording C, status -75). MUST_FIX_NAT_64BIT.md stays open.

## The rule
- An operator with a `Nat` on one side needs a `Nat` or a plain number on the other; the result is a `Nat`. Never a `Nat` with a `UInt64`. No shifts, no `&&& ||| ^^^` on `Nat`.
- `-` gives 0 below zero, `x / 0 = 0`, `x % 0 = x`, as Lean. `+` and `*` stop when the exact result is 2^64 or more.
- When a plain number may wait for its type: as for `UInt64` (`NumSpec`).
- Refused: a calculation of plain numbers only as a `Nat` (`let k := 3 - 5`).

## How it is built
| | in the tree | code |
|---|---|---|
| `+ - *` | built-in functions 11 12 13 (10 frees a list) | `g85`: 8, 7 and 12 words with the operands' pop |
| `/ %` | `.pair [.bin 9 ..]`, `.pair [.bin 10 ..]`: the operator of `UInt64` in a pair with one field, which no source text gives (the trick of `rd` and `len` on built lists) | as today |
| `x.toNat`, `k.toUInt64` | comes next, with the words from LISTS's stage `SmlSpec`; the tests make both of loops | |

**The stop needs no new code in front of the program:** the operation writes -75 into x10 and jumps to word 2, the second word of the exit for too little memory. No word number moves.
Changed code: `Par1` (`v103`, new `v400`), `NumC` (`u35`, `u121`, `k8`), `Own` (`o10`, `o11`, the range of prims), `Gen` (`g85`, `g32`, `g36`). The compiler grows from 852,560 to 855,920 bytes and compiles itself to the same bytes.

## Found while testing
- `*` left its result only on the stack; the code around it also reads t0. Two of eight hand-made programs gave a wrong value. Repaired; every operator must leave its result in both places.
- 10 as a number for a built-in function is taken by the freeing of a list.

## Proved (`Testing/nano/nat4/Stop.lean`, standard axioms)
`prim_exact`: Lean's exact result, or the stop, and that exactly from 2^64 on, for `+ - *`. `div_exact`, `mod_exact`. `add_test`, `mul_test`: the tests in the machine code say exactly that.

## Tests
`fuzz4.py` (random programs, rules against Lean; with `CODE=DIR` also the compiler and its machine code, run), `attacks.txt`, `nat4_planted.py`. First run: 300 programs with 6 inputs, 172 accepted: rules, machine code and Lean agree, stops included.

## Order
1. `.toNat`, `.toUInt64`, `.size`; 2. compiled code against Lean on random programs; 3. the proofs, stage by stage: parser, number rule, ownership, code generator, `Correct`, bridge; 4. the statements with `UsesNat` and `NoBig`, shown side by side to the owner before the gate; 5. `Int`.

## Found by type_place (2027-01-01)
`-n` and `UInt64.add n 3` with a `Nat` were accepted, because the front end read them as `n * M` and `n + 3` (FE_UNARY.md). Corrected. **A new type for an operator needs a look at every stage that writes that operator.**

## A named program for which the limit is proved
`Main/Side/NatWitness.lean`: its numbers stay below 2^64 on exactly the inputs of at most 64 bytes (`noBig_iff`); there the code gives Lean's answer (`answers`), on longer ones it stops with -75 (`stops`).
