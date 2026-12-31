# Weird, but it follows from the theorem

For the owner to judge, one by one: **allowed**, **repair in nano**, or **repair in the specification**. State: green 9782088e, 2026-12-31. `run.sh` (12 seconds) shows them again; `programs.txt` holds 122 odd texts. Nano and Lean never differed: nano gave Lean's answer or refused.

## A. The specification allows it (nano does not do it)

| | What | Shown by | Proposal |
|---|---|---|---|
| A1 | **Any code at all is a "correct" compiler, if the compiler claims that it needs more memory than the machine has.** `memoryNeeded` comes from the compiler itself, and nothing in the specification bounds it. Nano's own number is the least size with which the run gets through: right, but circular, so a leak would only raise the number and no theorem would fail | `Broken.lean`, `any_code`, `any_code_loaded` (proved) | **repair**: a clause with a formula a reader can check, such as `memoryNeeded ≤ a + b * (most values alive at once)` |
| A2 | A compiler that refuses every program is "correct" | `Broken.lean`, `refuses_all` (proved) | allow, but say it; or a list of programs that must be accepted, as a theorem |
| A3 | If the output is longer than its block, the theorem says nothing. In fact the code writes past the end and reports 0, "ok" | `run.sh`: one byte too many | repair is under way: status -3 |
| A4 | An input over 1 MB: the theorem says nothing. Nano runs all the same, without a word; the three tries gave the right answer | by hand, 1,048,577 and 2,097,153 bytes | say "refused", or raise the bound |
| A5 | The theorem's end needs that at the return address **no memory exists**. A real computer has memory there, so taken literally no real start meets the conditions | `Broken.lean`, `real_return` (proved) | **repair**: "the first time it reaches the return address" |
| A6 | `nano_theorem` says of the status only that it is not -1. That it is 0 or 1 stands in another theorem (`endsWith_finishes`, CleanStop) | reading | put it into the main theorem |
| A7 | What was read stays in the work memory after the end, for whoever gets that memory next | `run.sh`: the input is still there | allow for nano; LeanBox has to clear it |
| A8 | Nothing about time. `slow.lean` counts to 2^64: accepted, 876 bytes of code, "finishes" after thousands of years | `slow.lean` | allow |
| A9 | If nano misread the text (`+` as `-`), code **and** meaning would be wrong together, and the theorem would still hold | reading (`FrontEndOk`) | known, the biggest open spot |

## B. Same answer as Lean, and still a trap

| | Text | Answer | Why | Proposal |
|---|---|---|---|---|
| B1 | `match c with \| .red => 1 \| gren => 2` (`gren` is a slip for `.green`) | 2 for **blue** too | an unknown name in a pattern is a new variable and fits everything | **a refusal in nano**: such a name where the type has cases |
| B2 | `match o with \| some v => v \| nome => 9`; `match b with \| flase => 1` | fits everything | the same | the same |
| B3 | `def limit := 5`, then `match a with \| limit => 1` | 1 for a = 200 | the pattern does not look at the definition | the same: refuse a pattern variable with the name of a definition |
| B4 | a loop with too little fuel: `f 3 x 0 []` on 5 bytes | 3 bytes, status "ok" | the case `0` returns what is there | allow; a program can say so itself |
| B5 | `rd x 1000000` behind the end of the input | 0 | `getD .. 0` | allow; a checked read with a proof is planned |
| B6 | `rd x 0 / 0`, `% 0`, `>>> 64`, `<<< 65` | 0, the number itself, not shifted, shifted by 1 | Lean's `UInt64` | allow |
| B7 | `0 - 1`, `len x - 1` for an empty input | 18446744073709551615 | wraps | allow |
| B8 | `put o 256` | the byte 0 | only the low byte is kept | allow, or refuse a constant above 255 |
| B9 | an empty output | status 1, not 0 | nano's own choice | allow, or 0 for both |
| B10 | `def g (a a : UInt64) := a`, `g 1 2` | 2 | the later name hides the earlier one | refuse in nano? Lean takes it |
| B11 | a comment with signs that turn the direction of writing | runs, but an editor may show it in another order | Lean takes it too | **a refusal in nano**: such signs anywhere |
| B12 | bytes in a comment that are no valid UTF-8 | accepted | Lean as well | refuse with B11 |

## Memory, measured
`cat` needs between 8 and 32 MB for an input of 1 MB, a sum by recursion between 32 and 64 MB (64 bytes for each byte). With less: status -1, and the output block is untouched.

## The owner's answers
* **A1: repair** (2026-12-31). The owner's idea: a known limit in the specification, and small programs have to work within a small one, such as 1 GB; it can grow later. Proposed form: named small programs, each with a theorem that `memoryNeeded` stays below 1 GB for every input up to `maxInput`. A limit for all programs alone does not close the hole: a program may truly need more, and then the compiler has to be allowed to say so.
* **A5: repair** (2026-12-31).
* The others: open.
