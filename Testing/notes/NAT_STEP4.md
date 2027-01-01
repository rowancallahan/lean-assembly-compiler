# Step 4 of `Nat`: `+ - * / %`
Branch `keep_round1_nat4`, on MEMORY-SHARE's batch d4be48ae2. **State 2026-12-31: rules, `Sem` and the compiler's code are written and run; the PROOFS ARE NOT ADAPTED, the project does not build as a whole.** B2.bin is not replaced yet.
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
`fuzz4.py` (random programs, rules against Lean; with `CODE=DIR` also the compiler and its machine code, run), `attacks.txt`, `planted.py`. First run: 300 programs with 6 inputs, 172 accepted: rules, machine code and Lean agree, stops included.

## Order
1. `.toNat`, `.toUInt64`, `.size`; 2. compiled code against Lean on random programs; 3. the proofs, stage by stage: parser, number rule, ownership, code generator, `Correct`, bridge; 4. the statements with `UsesNat` and `NoBig`, shown side by side to the owner before the gate; 5. `Int`.

## State (2026-12-31, 05:20 UTC; paused, nothing here is gated)
On keep_round1_nat4, built on LISTS's base with UInt8 (40504e849, itself not gated when merged).
- Builds: the compiler and all of `Nano/Parser`. Fixed point: 869,556 bytes (13,768 more than the base). 1,000 random programs: rules, machine code and Lean agree, stops included; 0 wrong accepts, 0 wrong values.
- Does not build: `Nano/Expr`: `ShapeP` (4 places: 268, 318, 342, 650), `Correct` (`nat_ok`, 388 to 404: `binNV` has to be evaluated for each operator). `Nano/SelfHost/Bridge/EraseProg.lean:20` (`+` and `*` have a stop now: two cases more). `Nano/SelfHost/Cert` is the certificate of the old compiler text and has to be made again.
- Edited, not built since the merge: `Nano/Main` (`NatStop` built before it, `CleanStop`, `NeverFull`, `TopOn`, `ByHand`), `EvSem`, `Entry`.
- Not begun: `bridge` (a case for `.nat` wherever `.bin` has one, a rule `binN` for the meaning, one new stored theorem `br_subn` for `-`), the statements in `Main`, `Nano/Tests/ByHand`.

**Next step:** repair the three places above, then make the certificate again (`Cert`, `SrcLink`, `B2.bin`, `generated.sha256`) and build `Nano/Main`; then `bridge`; then the statements in `Main`, whose old and new lines go to the owner side by side before a gate. Open with the owner: `Joint.nano_theorem` and the other general theorems need the same visible condition as wording C (`UsesNat src = true → NoBig src input`), or a wider `NoCap`. `UInt64.toNat` as a constant (one line in `ExprSpec.prim`, LISTS needs it too) comes after this.
