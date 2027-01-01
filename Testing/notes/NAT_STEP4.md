# Step 4 of `Nat`: `+ - * / %`
State: rules and tests outside the compiler, `Testing/nano/nat4/` (`nat4.patch` over 86458bf0c, 26 lines net in four files). The stop: NAT_HEADLINE.md. MUST_FIX_NAT_64BIT.md stays open.

## The rule
- An operator with a `Nat` on one side needs a `Nat` or a plain number on the other; the result is a `Nat`. Never a `Nat` with a `UInt64`. No shifts, no `&&& ||| ^^^` on `Nat`.
- `-` gives 0 below zero, `x / 0 = 0`, `x % 0 = x`, as Lean. `+` and `*` stop when the exact result is 2^64 or more.
- When a plain number may wait for its type: the same rule as for `UInt64` (`NumSpec`), one clause more.
- Still refused: a calculation of plain numbers only as a `Nat` (`let k := 3 - 5`; the parser would have to change words it has already written); `.toNat`, `.toUInt64`, `.size` (next part; the tests use `toN` and `ofN` for them).

## How: built-in functions, not operators
The operations are built-in functions (`prim`) 11 to 15; 10 is taken (the freeing of a list). A built-in function may stop already today, in `Sem`, in the code generator and in the proofs of the stop; an operator never can.
Files that mention the operator table: 39. Files that mention built-in functions: 229, but most only pass them on; the places with one case per function are about 20 (`p = 9` and the like).
The code needs no new machine instruction: `+`: the stop if the sum is below `a`; `*`: if `a` is not 0 and `(a * b) / a` is not `b`; `/`, `%`: as on `UInt64`.

## Proved (`Stop.lean`, standard axioms)
- `prim_exact`: for each of the five operations and all words: Lean's exact result, **or** the stop, and the stop exactly if the exact result is 2^64 or more.
- `add_test`, `mul_test`: the two tests above say exactly that.

## Tests against Lean
The generators of NAT1, on the real rules. First runs: 600 dense and 600 order programs, 99 attacks: 0 wrong accepts, 0 wrong values. 10,000 of each and 9 planted mistakes: running.

## Order
`+ *` and comparisons, `- / %`, then `.toUInt64 .toNat .size`, then `Int`. The compiler and the proofs on MEMORY-SHARE's batch, when it has a commit.
