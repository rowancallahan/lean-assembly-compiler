# How much of each construct the compiler takes (2026-12-29)

Made by `Testing/nano/adv/limits.py` (every size 1, 2, 3 .. up to a text of 4 KB; "loops" and "defs, each an if" up to 16 KB) with the compiler of 693,656 bytes, native x86-64. In every row nano's largest program gives Lean's values.
**No wrong answer in any row.** "Accepts with raised limits": plain `lean` refuses the text because of its own limits (last section).

## 1. The compiler stops itself: status -1, no code
The limit counts over the WHOLE program, not per function: 35 small functions with one `match` each are too many, also a program with 31 structures, or 16 enums, or 6 structures and 20 nested matches.
`if`, loops and calls have no such limit. Cause (found by the coordinator, measured here): work memory is used up. Each match or structure makes the compiler go over the program
once more, and every pass takes a new block of 16 MB that is never freed, though only its first bytes are touched (an enum, an `Option` match and an enum match cost more than one block). So the limit moves with the memory the
compiler gets; the tables here are for the native shim with 896 MB. Largest number that compiles, one per function or declaration (`nanorun cur.bin`):

| work memory in MB | 512 | 640 | 768 | 896 | 1024 | 1400 | 1900 |
|---|---|---|---|---|---|---|---|
| functions with one match on a number | 10 | 18 | 26 | 34 | 42 | 66 | 97 |
| structures | 6 | 14 | 22 | 30 | 38 | 62 | 93 |

| construct | largest that compiles | one more | Lean on the largest | Lean on one more | bytes of the largest text | |
|---|---|---|---|---|---|---|
| nested match in the last arm | 34 | STOP -1 | accepts, same values | accepts | 1089 |  |
| nested (match) in the last arm | 32 | STOP -1 | accepts, same values | accepts | 1095 |  |
| nested (match) in the first arm | 32 | STOP -1 | accepts, same values | accepts | 1095 |  |
| nested match on an Option | 21 | STOP -1 | accepts, same values | accepts | 979 |  |
| nested match on an enum | 23 | STOP -1 | accepts, same values | accepts | 1133 |  |
| structures in structures | 29 | STOP -1 | accepts, same values | accepts | 1011 |  |
| path p.x.x.. | 29 | STOP -1 | accepts, same values | accepts | 1258 |  |
| structures and enums, half each | 20 | STOP -1 | accepts, same values | accepts | 933 |  |
| types with fields (sums) | 15 | STOP -1 | accepts, same values | accepts | 738 |  |
| enums of 5 names | 15 | STOP -1 | accepts, same values | accepts | 1038 |  |
| structures, then 20 nested matches | 5 | STOP -1 | accepts, same values | accepts | 883 |  |
| structures, each with a def | 30 | STOP -1 | accepts, same values | accepts | 2083 |  |
| defs, each a match | 34 | STOP -1 | accepts, same values | accepts | 2296 |  |
| defs, each a match on an Option | 21 | STOP -1 | accepts, same values | accepts | 1752 |  |
| one enum, defs that match on it | 23 | STOP -1 | accepts, same values | accepts | 1558 |  |
| lets, each a match | 32 | STOP -1 | accepts, same values | accepts | 1780 |  |
| structures | 30 | STOP -1 | accepts, same values | accepts | 1083 |  |
| enums | 15 | STOP -1 | accepts, same values | accepts | 858 |  |

## 2. A clean refusal (status 0 or 1, no code)
Part of these are forms that nano does not have at that size, not a limit of space.

| construct | largest that compiles | one more | Lean on the largest | Lean on one more | bytes of the largest text | |
|---|---|---|---|---|---|---|
| nested match (match ..) with | 1 | refused | accepts, same values | accepts | 134 |  |
| nested match on a structure | 1 | refused | accepts, same values | accepts | 207 |  later {31: 'STOP -1', 32: 'STOP -1', 33: 'STOP -1'} |
| scrutinees | 2 | refused | accepts, same values | accepts | 141 |  |
| nested let in the value | 1 | refused | accepts, same values | accepts | 121 |  |
| nested let in the body, ( ) | 248 | refused | accepts, same values | accepts | 3575 |  |
| let (c, d) := one after another | 124 | refused | accepts, same values | accepts | 3356 |  |
| parameters | 250 | refused | accepts, same values | accepts | 1782 |  |
| fields | 20 | refused | accepts, same values | accepts | 494 |  |
| constructors of an enum | 61 | refused | accepts, same values | accepts | 574 |  |
| constructors with a field | 18 | refused | accepts, same values | accepts | 888 |  |
| fields of one constructor | 9 | refused | accepts, same values | accepts | 388 |  |
| arms (enum) | 61 | refused | accepts, same values | accepts | 1361 |  |
| tuple type A × B × .. | 247 | refused | accepts, same values | accepts | 3368 |  |
| nested (a, b).1 | 0 | refused | - | accepts | 0 |  |
| nested ⟨ ⟩ : Q).x | 0 | refused | - | accepts | 0 |  |
| nested comments | 3 | refused | accepts, same values | refuses | 116 | not [1, 2] |

## 3. No limit found in a text of this size

| construct | largest that compiles | one more | Lean on the largest | Lean on one more | bytes of the largest text | |
|---|---|---|---|---|---|---|
| nested ( ) | 1994 | text | accepts with raised limits, same values | - | 4095 |  |
| nested a - ( ) | 665 | text | accepts, same values | - | 4093 |  |
| nested call f (f ( )) | 989 | text | accepts with raised limits, same values | - | 4096 |  |
| ~~~(~~~( )) | 798 | text | accepts with raised limits, same values | - | 4093 |  |
| chain a + b + .. | 998 | text | accepts, same values | - | 4095 |  |
| chain f a \|> f \|> .. | 791 | text | accepts with raised limits, same values | - | 4095 |  |
| nested if in then | 190 | text | accepts with raised limits, same values | - | 4093 |  |
| nested if in else | 190 | text | accepts with raised limits, same values | - | 4093 |  |
| nested if in the condition | 88 | text | accepts with raised limits, same values | - | 4063 |  |
| nested (if ..) + a | 147 | text | accepts with raised limits, same values | - | 4072 |  |
| ¬ (¬ ( )) in a condition | 794 | text | accepts with raised limits, same values | - | 4094 |  |
| nested ∧ ( ) | 331 | text | accepts with raised limits, same values | - | 4096 |  |
| nested \|\| ( ) | 330 | text | accepts with raised limits, same values | - | 4085 |  |
| chain ∧ | 397 | text | accepts with raised limits, same values | - | 4094 |  |
| chain ∨ | 397 | text | accepts with raised limits, same values | - | 4094 |  |
| chain && | 441 | text | accepts with raised limits, same values | - | 4094 |  |
| chain \|\| | 441 | text | accepts with raised limits, same values | - | 4094 |  |
| nested match on a pair | 99 | text | accepts, same values | - | 4063 |  |
| arms (UInt64) | 322 | text | accepts, same values | - | 4091 |  |
| patterns in one arm | 679 | text | accepts, same values | - | 4092 |  |
| locals: let one after another | 191 | text | accepts, same values | - | 4085 |  |
| locals: all used at the end | 154 | text | accepts, same values | - | 4081 |  |
| locals: lines without ; | 191 | text | accepts, same values | - | 4089 |  |
| nested let in an argument | 197 | text | accepts with raised limits, same values | - | 4080 |  |
| parameters of a loop | 142 | text | accepts, same values | - | 4087 |  |
| tuple (a, (a, ( ))) | 231 | text | accepts with raised limits, same values | - | 4082 |  |
| defs | 100 | text | accepts, same values | - | 4087 |  |
| defs that call the one before | 92 | text | accepts, same values | - | 4078 |  |
| sections | 329 | text | accepts, same values | - | 4090 |  |
| letters of a name | 1978 | text | accepts, same values | - | 4096 | not [735, 1281] |
| letters of a local | 1991 | text | accepts, same values | - | 4095 |  |
| digits of a number (0..01) | 3989 | text | accepts, same values | - | 4096 |  |
| blank lines | 3993 | text | accepts, same values | - | 4096 |  |
| spaces | 3993 | text | accepts, same values | - | 4096 |  |
| nested put | 270 | text | accepts with raised limits, same values | - | 4092 |  |
| nested bpush | 398 | text | accepts with raised limits, same values | - | 4094 |  |
| loops | 196 | text | accepts, same values | - | 15960 |  |
| loops with match | 175 | text | accepts, same values | - | 15988 |  |
| defs, each an if | 273 | text | accepts, same values | - | 15993 |  |

## 4. Lean's own limits
nano accepts programs that plain `lean` refuses only because of two default settings of Lean: `maxRecDepth` (512, nesting) and `synthInstance.maxSize` (128, the search for `Decidable`; the message only says "failed to synthesize").
Smallest case found: 64 nested `∧` in one condition (63 are accepted). With the limits raised Lean accepts all 54 such programs of `lexgen.py deep`, with nano's values. `judge.py` excuses a program only if the first message can be such a
limit, Lean accepts it with raised limits, and the values agree; it prints how many it excused.
