# `awk`: the plan, and how far it is
**All steps are done:** a specification that runs, compared with three real awks; and a program for all of it, proved to do what the specification says (`awk_correct` in [proofs/awk.lean](proofs/awk.lean)) or to stop and say that there is no room.

## Map of the specification
**Read these 110 lines first; they carry the meaning:** `eval` (60 lines: what each expression gives) and `exec` (45 lines: what each statement does), both in [proofs/AwkSpec.lean](proofs/AwkSpec.lean).

| Where | Lines | What | Read it? |
|---|---|---|---|
| [AwkTree.lean](proofs/AwkTree.lean), numbers | 90 | `compute`: the six operations and when they stop; `textNum`: the number at the start of a text; the reasons | `compute` yes, the rest if a number looks wrong |
| AwkTree.lean, trees | 65 | `Expr`, `Stmt`, `When`: what a program is made of | yes, as the list of words for `eval` and `exec` |
| [AwkSpec.lean](proofs/AwkSpec.lean), values and texts | 125 | `compareVals` (number or text?), `splitBy` (fields), `replaceFrom` (`sub`, `gsub`), `formatted` (`printf`) | `compareVals`; the others one by one when needed |
| AwkSpec.lean, state | 70 | variables, arrays, fields; what happens to `$0` when a field changes | `setField`, `setVar` |
| AwkSpec.lean, expressions and statements | 155 | **`eval`, `exec`** | **yes** |
| AwkSpec.lean, rules | 80 | which rule runs when, files, `BEGIN`, `END`, the options | `applies`, `runAll`, `spec` |
| [AwkRead.lean](proofs/AwkRead.lean) | 360 | only how text is read: words, backslashes, which sign binds tighter | no: no meaning in it, and a mistake here shows in the comparison with the real awks. The table of levels above `exprAt` is worth a look |

`awk [-F SEP] [-v NAME=VALUE ..] 'PROGRAM' [FILE ..]`: for each line, split it into fields and run the rules that fit.

## In
* **Rules:** `BEGIN`, `END`, `/pattern/`, an expression, a range `a, b`; a rule without `{ }` prints the line.
* **Fields:** `$0`, `$1`, `$NF`, `$(i + 1)`; writing to one builds `$0` again. `NF NR FNR FS OFS ORS SUBSEP FILENAME RSTART RLENGTH`. `FS`: a blank, one character, or a pattern.
* **Statements:** `print`, `printf`, `if else`, `while`, `do`, `for (;;)`, `for (k in a)`, `break`, `continue`, `next`, `exit`, `delete`.
* **Expressions:** `+ - * / % ^`, comparisons, `~ !~`, `&& || !`, `?:`, `=` and `+=` ..., `++ --`, two values side by side, `in`, `a[i, j]`.
* **Functions:** `length substr index split sub gsub match tolower toupper sprintf int`. `printf`: `%d %i %s %c %%` with width, `-`, `0` and precision.
* Patterns are the ones of `grep -E` (`lib/Read`, `lib/First`, longest match proved), with awk's rule for a backslash inside `[ ]`.

## Missing against POSIX
On purpose (this awk reads its input and writes one output, nothing else): `getline`, `system`, pipes, `print > file`, `close`, `ENVIRON`.
Not there; the program is refused at the start, unless it says otherwise:
* functions of one's own (`function f(x)`);
* numbers that are not whole, and with them `sin cos atan2 exp log sqrt`, `rand srand`; `CONVFMT` and `OFMT` may be set and change nothing;
* `printf`: `%o %x %X %u %e %f %g`, the signs `+`, blank and `#`, and `*` as a width (the run stops when it gets there);
* `RS` (a line always ends with a newline), `ARGC`, `ARGV`;
* a program with nothing but `BEGIN` waits for the end of its input all the same: the launcher reads everything before the program starts (`< /dev/null` helps);
* `-f PROGRAMFILE`; an operand `NAME=TEXT` between the files (it is taken as the name of a file, and the launcher stops); `-v NF=..`.

## Numbers
The owner's decision (2026-12-30): **whole numbers only, from -2^53 to 2^53.** There the real awks, which use floating point, are exact too, so all agree. What would leave this range stops the run with status 2 and a reason:

    awk: 7 / 2 is not a whole number; this awk calculates with whole numbers only

What was printed before such a stop is thrown away, with every stop: the text that goes out is either the output or the reason.

`int(7 / 2)`, `int("3.9")` and `printf "%d", "3.9"` are allowed: 3, exactly. So a number never comes out wrong without a word, but averages and prices do not work. A field `3.14` can be printed and compared as a text, not calculated with.

Only the first part of AwkTree.lean (`compute`, `textNum`, `intText`) knows what a number is.

## Specification
1. Text to words, words to a syntax tree (`inductive Expr`, `inductive Stmt`). The hard corners are fixed here: `/` as division or pattern, values side by side, `a = b ~ c`, `print a > b` (refused), newlines as `;`.
2. A state (variables, arrays as lists of pairs, the line, its fields, the output) and an interpreter over the tree with a step limit. A value is a number, a string, or a field that looks like a number; the comparison rules of POSIX hang on that.
3. **Theorem:** if the interpreter ends within its limit, the tool gives its output and status. If the limit is too small, nothing is claimed. The limit in the program is 2^40 steps, which no real run reaches.

`for (k in a)` has no fixed order in POSIX. I take the order in which the keys came in; the fuzzer sorts such output before comparing.

### Where the real ones differ
mawk 1.3.4, gawk 5.2.1 and original-awk (2023-11-27) are asked; what two of them say counts.
* `substr(s, -1, 3)`: a start below 1 counts as 1, as in gawk and original-awk. (Counting the places before the text, as the words of POSIX may be read, would give one letter.)
* `$0` keeps the kind of what it was given: after `$0 = "10"` it is a text, so `$0 < 9`; put together again from its fields (`$1 = 10`, `NF = 1`) it is a text too, as in gawk and original-awk (mawk: a number). Only a line from a file is a number if it looks like one. (Found by the fuzzer after the proof: the specification had it wrong, so the program did too.)
* `NF = "3x"` makes NF the number 3; the real ones keep the text for `print NF`.
* A field that is not there is an empty text, no number: `$5 == 0` is false. A variable that was never set is both.
* A name that is used as a variable and as an array stops the run when it gets there; the real ones refuse the program at the start.
* `a + b = 1` is wrong, `a && b = 1` is not. `(x) = 1` is wrong.
* `print length / 2` divides (mawk begins a pattern there).
* `a[i++] = i++`: the real awks disagree about which side comes first; here the key does.
* A backslash in a pattern before one of `` !#%&,-:;=@_~`` or a blank changes nothing, as in the three real ones. `\<`, `\>`, `\'`, `` \` `` and other letters are refused: gawk gives them a meaning.
* `/+/`: a repetition with nothing in front of it is open in POSIX. gawk looks for a `+`, mawk and original-awk refuse it; here it finds the empty text, as in GNU `grep -E`.
* A range that goes backwards (`[z-a]`) is refused; gawk does too, mawk and original-awk take it.
* A backslash before another letter (`"\q"`), `\x41`, `0x10` and `**` are refused: the answers differ.
* An empty FS makes every byte a field.
* `%c` of an empty text is a 0 byte.
* Bytes, not letters: `length("é")` is 2, as with LC_ALL=C.

## Program
* A parser in one function with an explicit stack; it writes the tree as numbers into a buffer.
* One evaluator that calls itself on the parts of the tree, with one structure for the whole state.
* Strings lie in one long buffer, a value is where it starts and ends. After each line what is still needed is copied into a second buffer, and the two change places.
* Arrays: one table for all elements, searched from the start; a hash of the key stands in front.

## What nano lacks for it (tried on 2026-12-30 with both compilers)
| | green | with freed memory (3ead5591) | instead |
|---|---|---|---|
| functions that call each other (`mutual`) | refused | refused | one function with a number for "expression" or "statement" |
| a tree as an `inductive` that contains itself | refused | refused | the tree as numbers in a buffer; one more proof that it stands for the tree |
| a function that calls itself twice and passes a structure with buffers along | works | works | |
| depth of calls 650,000 | works | works | |
| a new buffer of 100,000 numbers, thrown away, 5000 times | out of 1 GB of memory after about 2 s | still running when I stopped it after 100 s | on green: two buffers used again and again, as above |

Nothing blocks. Green is enough, if strings are copied between two fixed buffers. The version with freed memory would make this simpler: a new buffer per line. **I would build for green.**
Limits that follow: program, files and output as for the other tools (1 MiB in, about 1.4 MB out); all living strings together about 2 million characters, then a clean stop.

## Steps, each pushed and reported
1. **Done.** Spec and parser. The spec is run against the real awks before any proof (`fuzz.py --spec 1000 1 awk`): of 3000 runs, measured again on 2026-12-31, 2660 are equal to at least two of the three real ones, 274 are refused by all, and 66 were **not compared**: 42 stop here because of a number, in 20 no two real ones agree, 4 damaged programs are refused only here. The program itself, 3000 runs: 2671 equal, 256 refused by all, 73 not compared. In 6 % one of the three real ones says something else. A sixth of the random programs is damaged on purpose. 23 mistakes planted in the specification, all found (`plants.txt`). `awk_corners.txt`: 146 small programs about corners. No program yet, so nothing is proved.
2. **Done.** The program without patterns, arrays and `printf`, and its proof. The parts:

   | | program | proof |
   |---|---|---|
   | numbers | `lib/Whole`, `lib/Heap` | `Whole`, `ReadNum` |
   | words | `lib/AwkWords` | `Word*` |
   | tree | `lib/AwkParse` | `Tree*`, `RuleRead` |
   | values, fields, the two halves | `lib/AwkRun` | `Mem*` |
   | the interpreter | `lib/AwkEval` | `EvalSteps`, `EvalProof`, `ExecProof` |
   | rules, lines, files, options | `tools/awk.lean` | `RunProof`, `FileProof`, `StartProof`, `awk` |

   Compared with the real awks: the program about 15,000 times, more than half of them really (the others stop with "not there yet"), the specification about 7500 times since step 1; 19 mistakes planted in the program, all found.
   Two differences were found after the proof: the kind of `$0` (put right in the specification, then in program and proof) and a text as the new `NF` (left).
3. **Done.** Patterns: `/x/`, `~`, `!~`, `match`, `sub`, `gsub`, and FS as a pattern. The matcher is the one of `grep` and `sed` (`lib/Pat`, `lib/First`), proved there. New:

   | | program | proof |
   |---|---|---|
   | awk's writing of a pattern into that of `grep -E`; the patterns that have been read are kept, so that a loop reads each one once | `lib/AwkPat`, `lib/ReadIn` | `EreText`, `Cache`, `ReadIn` |
   | FS as a pattern | `lib/AwkRun` | `MemPat`, `MemSplit` |
   | `~`, `match`, `sub`, `gsub` | `lib/AwkFind` | `MemSub` |

   `split` writes an array, so it goes with step 5. A pattern that takes more than 65,536 numbers is refused (specification too; this limit is ours, not POSIX's); all patterns of a run together may take about 1.5 million, then `there is no room left for texts`.
4. `printf` and `sprintf`: **done** (AwkForm.lean 100 lines, proofs/MemForm.lean 640). A width or a precision over 65,536 is refused (specification too; this limit is ours, not POSIX's).
5. Arrays, `split`, `for (k in a)`, `delete`, `in`: **done**.

   | | program | proof |
   |---|---|---|
   | one table for the elements of all arrays, six numbers each | `lib/AwkTable` | `MemTable` |
   | `delete`, `length`, `in`, the key `i, j` | `lib/AwkTable` | `MemArr` |
   | `for (k in a)`: the keys are put aside when the loop begins | `lib/AwkTable` | `MemLoop` |
   | `split` | `lib/AwkTable` | `MemPieces` |

   Every element is looked for from the start of the table (a hash saves the comparison of the texts, not the walk). At most 50,000 elements in all arrays together, the keys that loops still have to come to included; then `there is no room left for texts`. POSIX leaves the order of `for (k in a)` open; here it is the order in which the elements came, in the specification too.
   **Not proved, and left so:** when there is room. A program that always says "no room" would satisfy the theorem; that ordinary programs run is tested. `room.py OUTDIR` runs 29 of them on inputs of up to 0.8 MB, each must print what gawk prints.

It is the largest tool so far.
