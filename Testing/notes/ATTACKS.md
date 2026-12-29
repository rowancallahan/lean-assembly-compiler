# Are the attacks good enough?

State 2026-12-29. Test code: `Testing/nano/adv`. Nothing here is proved.

**The question.** The proofs take nano's rules as given; only programs compared with Lean find a rule that says the wrong thing. Would the test programs notice a mistake?

**How it is measured** (`cm.py`, `cmall.py`). The compiler's own source has 3,219 comparisons `if a < b then`. Each is forced to always true and to always false, 6,438 trials; the broken compiler is built and gets all test programs.
Noticed: a right program comes out different, or a wrong one is accepted. This breaks the code, not the rule: the proof would catch it. It stands for a rule with the same mistake.

| | trials | |
|---|---|---|
| all | 6,438 | |
| not noticed before | 1,731 | 27 % |
| of these: no test program ever meets the case (`reach.py`) | 636 | |
| the complete sets of the generators meet it (`cover.py`; the gate has a sample) | 99 | |
| **nothing meets it: `why.tsv`, each with a reason** | **537** | 8 % |

The number after the new programs: at the end of this file, once the run is through.

## Why nothing meets them
Read off the source, not proved. 

| class | trials | why |
|---|---|---|
| code | 202 | the stages behind the front end: parser (35), ownership (66), code (101). **Right** programs would have to meet these: next section |
| refuses more | 125 | the forced value only makes nano refuse more: 109 are nano's table of reserved words (gate step `kw_probe` tries every word); field names such as `instX`, equal patterns, `Int` and `Float` as namespaces |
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
