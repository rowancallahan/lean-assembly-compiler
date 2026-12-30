# Are the attacks good enough?

State 2026-12-30. Test code: `Testing/nano/adv`. Nothing here is proved.

**The question.** The proofs take nano's rules as given; only programs compared with Lean find a rule that says the wrong thing. Would the test programs notice a mistake?

**How it is measured** (`cm.py`, `cmall.py`). The compiler's own source has 3,219 comparisons `if a < b then`. Each is forced to always true and to always false, 6,438 trials; the broken compiler is built and gets all test programs.
Noticed: a right program comes out different, or a wrong one is accepted. This breaks the code, not the rule: the proof would catch it. It stands for a rule with the same mistake.

| | trials | |
|---|---|---|
| all | 6,438 | |
| not noticed before (`cmall_before.tsv`) | 1,731 | 27 % |
| **not noticed now** (`cmall_after.tsv`) | **1,333** | **21 %** |

The 1,333:

| | trials |
|---|---|
| nothing meets the case; `why.tsv` has a reason for each | 422 |
| only the complete sets of the generators meet it (`cover.py`; the gate has a sample); the first program that meets it is among those tried here | 89 |
| our programs meet it, and no result changes for the worse: **no reason looked up one by one** | 822 |

The 822 are what is still open. Either a second check covers the broken one, or our programs meet the case only where it makes no difference; the measurement does not tell which. In 51 of them the broken compiler accepts more programs, all of them right in Lean.

A correction: the first version of this table had 537 trials that nothing meets. That was measured with fewer programs. 115 of them are noticed by the final ones: names one letter off a reserved word (`dbg_tracZ`), which a broken word table refuses.

## Why nothing meets them
Read off the source, not proved. 

| class | trials | why |
|---|---|---|
| code | 202 | the stages behind the front end: parser (35), ownership (66), code (101). **Right** programs would have to meet these: next section |
| refuses more | 10 | the forced value only makes nano refuse more: field names such as `instX`, equal patterns, `Int` and `Float` as namespaces |
| error value | 102 | `== 0` forced to false: 0 stands for "the tokens are malformed", and the lexer writes none such |
| earlier | 42 | the generators have programs that break this rule, and a stage before it refuses them: chains `a < b = c`, `Option (Option ..)`, `X.add b`, `;` between definitions, `p.0`, a structure without fields |
| form | 30 | a second look at the form of a token (a name is always written as 14, length, letters), or at the order of nano's own type table |
| size | 20 | texts of more than 16 MB, numbers of more than 2^60: the compiler's memory ends before (`COMPILER_LIMITS.md`) |
| end | 12 | reading past the end gives 0, and 0 is refused as well |
| self-check | 4 | the check of the compiler's own output |

"earlier" is the class to watch: whoever relaxes an earlier stage takes a guard away, and the later check has then no test.

## The 202 behind the front end, with ordinary programs
`codecheck.py`, table `code.tsv`: 5,994 right programs (the full set of `expr/terms.py`, 46 command line tools, drivers, the compilers' own source, long and deep generated ones).

| | parser | ownership | code | all |
|---|---|---|---|---|
| other code for some program: the ordinary tests notice it | 0 | 0 | 10 | 10 |
| the case occurs, the code stays the same | 0 | 0 | 8 | 8 |
| the line never runs at all (8 lines, both values): `y2` (2), `v209`, `o15`, `o22`, `o28`, `o32`, `u95` | 6 | 8 | 2 | 16 |
| a limit (table full, block too long) that no program meets | 13 | 12 | 13 | 38 |
| an error value (0) that never comes | 7 | 2 | 17 | 26 |
| the check always passes: an earlier stage has seen to it | 9 | 44 | 51 | 104 |

So 184 are met by nothing that we have. To remove them for a smaller compiler: the first candidates are the 8 lines that never run; for each a proof is needed that it cannot run, because the code is proved equal to the rules as they stand, checks included. Decided on 2026-12-29: nothing is removed now, the compiler is under its size limit; whoever changes one of these defs next looks at its line. "Never" is what 5,994 programs and the attacks show, not a proof.

**Limits, tried with texts of 8 KB to 1 MB** (every construct of `limits.py` in 8 sizes, 584 texts): 85 compile, 283 are refused, 142 stop for lack of work memory (status -1), 25 because a list of the compiler is full (status -2), 49 take more than 60 s: brackets, calls and `|>` nested or chained over more than about 64 to 128 KB, where the time grows with the square of the length. Of the 85, 80 have Lean's values, for 5 Lean gave no answer; none is different.
They meet 3 of the 38 limits, all in the parser: nodes of the tree (16,384), nodes open at once (4,096), one of 2,048 that a text with thousands of loops fills; 35 stay unmet. They are kept as a test: `bigtext.py`, today's outcomes in `bigtext.txt`. Once the compiler frees memory the stops must become fewer, and every text that then compiles goes to Lean.

## What the new programs try
`lexgen.py`, the parts are described at its head. Found with them: five wrong accepts, one of them with a wrong value (`value_of%b`, `:=~~~a`, `a<-b`, `= a => e`, names in front of the first `def`), all repaired in 183015fb.

**The compiler with `Bytes` (183015fb).** Wrong: 0.

| part | programs | accepted |
|---|---|---|
| `newbytes`: the word as a type in every place, as a name, part of names, mixed with `List UInt8` | 63,692 | 1,154 |
| `built`: `rd`, `len`, `len'` on lists with words above 255, out of fields, results, pairs, loops; two lists in every order of the two words; the input given to both kinds of parameter; every shape of `m` | 20,748 | 4,338 |
| the gate's sample of all others | about 100,000 | about 8,800 |
| **the complete sets of all others**, against the compiler that had been judged on them in full (`lost.py`): 174,820 accepted by the old one; the new one makes the same code for all it still accepts, and accepts 153 more, all judged | 5,502,516 | 174,023 |

`lost.py OLD NEW` lists what an older compiler accepts and a newer one refuses, and sends to Lean only what is new or compiles to other code. Right programs that 183015fb refuses and its forerunner took: a name directly in front of `%` (`a%1`, `y% 3`), as decided (`accept_lost.txt`): 230 programs in the complete sets, and no other.

## One namespace around everything
`namespace Abcdef .. end Abcdef` around the whole text, `m` too, is accepted by nano on purpose (`DsSpec.frame`: all definitions in the same namespace). The program's `m` is then `Abcdef.m`; Lean knows no `m` at the top. The tests ask Lean for `Abcdef.m`; values agree.

## The compiler that frees lists (3012d219, on keep_round1_memory)
Wrong values: 0. Stops for lack of memory in loops whose lists all die: 0.

| test | programs | accepted | |
|---|---|---|---|
| `stops.py`: ran out of memory with the first such compiler (955b9be9) | 85 | 85 | all run through |
| `stops.py`, forms of a last read | 2,992 | 2,490 | 0b61f4a6 ran out of memory in 983 of them |
| `frees.py 31 20000`, 200 rounds | 20,000 | 10,881 | |
| `frees.py 8 300 5000`, 5,000 rounds | 300 | 158 | |
| `newbytes`, `built`, `known` | 86,408 | 5,642 | |
| ordinary and list programs, values against an older compiler (22e13773; with `Bytes` 183015fb), 7 inputs | 8,994 | 7,663 | 7,082 the same, 581 where the older one runs out of memory and this one runs through; it accepts exactly what 183015fb accepts |

Would `frees.py` notice a wrong free? With the compiler's own check switched off and one mistake planted (`freecontrol.py`): four that free too early or twice give 18 to 77 wrong programs, no mistake gives 0. With the check on, such a mistake costs memory, not a value.

## The merged compiler (3ead5591)
Wrong values: 0. Wrong accepts: one hole, older than all versions tested (green 22e13773 has it, too).

**The hole: stray words.** After the dots stage an enum is a list of names without `|`, so a name that follows is read as one more constructor.
(A) Behind an enum the rule forbids a name, but `Bool` is still a word of its own there and becomes a name later: `| red | blue Bool`, `deriving BEq Bool`.
(B) A text that uses `Bool` or `true` gets the enum of `Bool` in front, and names that stand first in the text become its constructors; only the text's very first word was looked at, so `section` / `foo bar` / `end` and `namespace Nn7` / `foo` pass.
The rule (`Nano/Lexer/DotSpec.lean`) and the code agree, so no proof is contradicted: the rule was wrong. Repaired in the text batch. It was found by the complete set `own` only after enums and sections were among the base programs. `stray` and `every` look for such words now.

| test | programs | accepted | wrong |
|---|---|---|---|
| `stops.py`: the 85, the forms of a last read | 3,077 | 2,575 | 0 |
| `frees.py`, 200 and 5,000 rounds | 20,300 | 11,276 | 0 |
| `optforms.py`: `a%b`, `(8 : UInt64)`, `if` with `[]`, more than 100 matches and structures | 160,583 | 53,060 | 0 |
| `names`, `pipes` | 107,054 | 96,679 | 0 |
| `known`, `newbytes`, `built` | 86,408 | 5,646 | 0 |
| the complete sets against 183015fb (`lost.py`): nothing lost; changed code to Lean, at most 6,000 per set, `own` in full | about 5.5 million | | 9, the hole |
| `stray` | 166,280 | 3,612 | 3,182, the hole |
| `every` | 114,016 | 752 | 202, the hole |

Values against the older compilers, 7,663 programs: 7,082 the same, 581 older ones out of memory, 0 different. Frees: of 176,883 accepted programs none is compiled without them (`nofallback.py`).
Big texts (`bigtext.py`, 584): 131 compile, 361 refused, 0 out of work memory (142 before), 41 with a full list, 51 without an answer in 60 s.

## With lists taken apart (4cb2be54), texts (dc5837e1), both (5d84c48b)
Wrong values: 0. The hole of stray words is closed from dc5837e1 on; before it, 4cb2be54 still had it (2 programs of `listforms.py`, 152 of `stray`).
In the tables: programs / accepted / wrong. **4cb2be54** against 3ead5591, the complete sets, 5.67 million programs: nothing lost, nothing gained, the same code for all; 32,816 accepted programs, all with their frees.
**dc5837e1**: `stray` 166,280 / 424 / 0, `every` 114,016 / 550 / 0. 6 right programs are lost, all because `String` is now a reserved name.

| 5d84c48b | programs | accepted | wrong |
|---|---|---|---|
| `listforms.py`: `[]` and `b :: t` in heads and in `match`, three deep, with other arguments, names, one word changed, stray words, long lists, many rounds | 499,226 | 11,616 | 0 |
| `textforms.py`: every character, lengths, places, the borders of a text, names, one word changed, stray words | 408,952 | 10,974 | 0 |
| `bothforms.py`: texts and list patterns in one program | 394,274 | 6,819 | 0 |
| `small.py`: ALL programs up to a size: `put`, `prop`, `bool`, `word` | 603,154 | 151,847 | 0 |
| `holes.py`: every two names or numbers replaced by `_` | 226,139 | 350 | 0 |
| `lexgen.py`: `stray`, `every` | 280,296 | 974 | 0 |

The small sets are complete, so for these shapes nothing is left to try: `a op b`, `¬`, `!`, `∧`, `∨`, brackets and conditions in every order up to three operators.

## Lists that grow (17853291)
Wrong values: 0. Wrong accepts: 0. Lists lost: 0.

| test | programs | accepted | wrong |
|---|---|---|---|
| `growforms.py size`: lists around every block size, up to 131,076 numbers | 1,476 | all | 0 |
| `alive`: many lists at once, up to 294,918 numbers | 3,000 | all | 0 |
| `end`: work memory to the byte. Below the least amount always status -1 and no output, from it on the value | 411 | all | 0 |
| `huge`: lists of 2^21 - 1 to 2^23 + 5 numbers, outputs up to 8 MiB | 21 | all | 0 |
| `reuse`: twice the rounds never need more memory | 300 | all | 0 |
| `leak`: the heap walked at the end, one block left, the output | 28,300 | 14,165 | 0 |
| `frees.py`, 200 and 5,000 rounds; `stops.py` | 23,377 | 13,801 | 0 |
| `stray` | 166,280 | 424 | 0 |
| all new forms by value against 5d84c48b (`SETS=forms lostval.py`), nothing lost or gained | 2,766,086 | 337,950 by both | 0 |
| the complete sets by value against 3ead5591 (`lostval.py`) | 5,833,021 | 229,817 by both | 0 |

In the complete sets 31,606 different pairs of codes were run on 6 inputs. 22 programs are new (large ones that filled a list before; right in Lean), 11 are gone (the old hole; Lean refuses them). Frees: 26,399 accepted programs, none without them.
A program that needed 32 MB to 1 GB needs 1 to 2 MB; the smallest runs in 496 bytes.
**A false alarm on the way:** `leak` compared memory with the number of rounds and called 9 programs wrong whose lists really get longer. It walks the heap now. A compiler without frees fails it in every program.

## Lists that are built (5ebcbfc28)
Wrong values: 0. Wrong accepts: 0. Lists lost: 0.

| test | programs | accepted | wrong |
|---|---|---|---|
| `buildforms.py`: random programs of the grammar | 39,821 | 28,518 | 0 |
| elements, uses, line breaks | 22,379 | 12,377 | 0 |
| one word changed, stray words, `_` for names | 255,028 | 1,116 | 0 |
| `small.py build 3`, complete; `build 4`, each 20th | 141,794 | 38,073 | 0 |
| 300 and 900 rounds, the heap walked | 5,700 | 4,215 | 0 |
| `growforms.py size`, `end`; `frees.py`; `stops.py` | 13,547 | 8,614 | 0 |
| all new forms against 17853291 | 2,766,086 | 337,950 by both | 0 |
| the complete sets against 17853291 | 5,672,438 | 176,779 by both | 0 |

For every program that 17853291 accepts too, the machine code is the same, byte for byte. Nothing is lost; about 3,300 programs are new, all right in Lean. Frees: 107,004 accepted programs, none without them. Big texts: 134 compile, 395 refused, 0 with a full list, 7 out of work memory, 48 without an answer in 60 s.
**The 48 big texts without an answer in 60 s** are a limit, too: one gets neither a program nor a refusal. All of them are ONE construct nested or chained thousands of times, from 128 KB on; none could compile, each is far over a limit of `COMPILER_LIMITS.md`. Many defs, structures, enums, long names or long lists of `let`s are not among them. The smallest text of each form without an answer:

| from | forms |
|---|---|
| 128 KB | brackets, `~~~( )` |
| 256 KB | `a - ( )`, `f (f ( ))`, a chain of `\|>` |
| 512 KB | `if`, `¬ ( )`, `∧ ( )`, `\|\| ( )`, `put`, `bpush` and `let` nested; `match` nested on an `Option` or a structure |
| 1 MB | `match` in an arm, on an enum or a pair; patterns in one arm; parameters of a loop; constructors of one enum; nested tuples; loops with `match` |

With more time 11 of 12 tried ended with a refusal, after 1 to 35 minutes (3ead5591). The time grows with the square of the depth; the cause is in the rewriting stages in front of the parser, which has the limit.

Of `small.py build 3` 1,634 programs are right in Lean and refused by ownership: the left end of `++` in a `let` or an argument is written on, and it is needed again (`let r := y ++ y; r`). `[] ++ y ++ y` works.

## Every feature with every other one (17853291, 5ebcbfc28)
`pairs.py`: 51 features, 1,326 pairs, each pair in 7 arrangements, 9,282 programs. Lean takes 9,275, nano 6,518, wrong 0. **No pair of features that nano takes alone is always refused.**
7 of the 51 are not taken alone: `let c := a < b` (a `Bool` name), a def by several equations on numbers, `<|` with `|>`, `max`, and three ways to build a list with `::` and `++` (the next step of the lists).
5ebcbfc28, which builds lists: 55 features, 1,540 pairs, 10,780 programs, 8,583 accepted, wrong 0, again no pair always refused. A structure or enum directly behind a def that builds or matches a list is refused; it will be repaired.
Without these, 412 of 6,930 programs are refused, all by arrangement: a `match`, or a `let` that takes a structure or a pair, in the middle of a calculation (`(match .. ) * 3`), and a section in a section.

## 60 of the 822 unnoticed trials, one by one
Drawn with `sample.py 60 20261230`; one line each in `sixty.tsv`. nano itself is right in all 60; the question is why breaking the comparison is not noticed.

| | trials |
|---|---|
| a real gap: a program that shows it exists, our sets did not have it | 15 |
| a second check refuses the same programs, shown by breaking both | 4 |
| a second check refuses them, hand-written programs tried | 19 |
| no effect on the result | 7 |
| accepts more, which is right in Lean | 2 |
| inference of ownership only: the proved check behind it decides | 5 |
| not decided: about 29,000 changed programs show nothing, no second check found | 8 |

So about a quarter of the 822 are gaps in the programs, not in the compiler. Of the 15, 6 are names one letter off a reserved word, 1 is a reserved name for a structure, 3 are operators beside `|>`, 5 stand alone. `names` and `pipes` are made after them.

**After it, a program for every trial that has one** (`witness.py`): of the 421 unnoticed trials from number 4,700 on (behind the front end), the programs with lists and texts notice 58: 52 refuse a right program or change its code, 6 accept a wrong one. Those programs are in `fixed.json` now, 51 in all, and run in the gate in about a second. The front end's trials are not done yet (24 of 692).

## A test that tested nothing
`buildforms.py rounds` reported 0 wrong with 0 of 2,324 programs accepted: every frame had a `Bytes` parameter in front of the input list, which nano refuses. `frees.py` fails now if nothing is accepted. So read "0 wrong" only together with the number accepted.
