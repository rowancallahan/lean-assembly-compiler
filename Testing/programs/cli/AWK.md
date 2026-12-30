# Plan for `awk` (nothing is built yet)

`awk [-F SEP] [-v NAME=VALUE ..] 'PROGRAM' [FILE ..]`: for each line, split it into fields and run the rules that fit.

## In
* **Rules:** `BEGIN`, `END`, `/pattern/`, an expression, a range `a, b`; a rule without `{ }` prints the line.
* **Fields:** `$0`, `$1`, `$NF`, `$(i + 1)`; writing to one builds `$0` again. `NF NR FNR FS OFS ORS SUBSEP FILENAME RSTART RLENGTH`. `FS`: a blank, one character, or a pattern.
* **Statements:** `print`, `printf`, `if else`, `while`, `do`, `for (;;)`, `for (k in a)`, `break`, `continue`, `next`, `exit`, `delete`.
* **Expressions:** `+ - * / % ^`, comparisons, `~ !~`, `&& || !`, `?:`, `=` and `+=` ..., `++ --`, two values side by side, `in`, `a[i, j]`.
* **Functions:** `length substr index split sub gsub match tolower toupper sprintf int`. `printf`: `%d %i %s %c %%` with width, `-`, `0` and precision.
* Patterns are the ones of `grep -E` (`lib/Read`, `lib/First`, longest match proved), with awk's rule for a backslash inside `[ ]`.

## Out
* `getline`, `system`, pipes, `print > file`, `close`, `fflush`, `ENVIRON`, `RS` other than a newline, `srand rand sin cos atan2 exp log sqrt`, `-f`.
* Functions of one's own: second step. The interpreter gets a call stack anyway, so they should fit in later.

## Numbers: the one decision for the owner
Real awk calculates with 64-bit floating point. Three ways:
1. **Whole numbers only, exact up to 2^53 (my proposal for now).** There the real awk is exact too, so both agree. Everything that would leave this stops the run with status 2 and no output: `7 / 2`, `"3.14" + 1`, `%f`. `int(7 / 2)` is allowed, it is exact. So a number never comes out wrong without a word, but averages and prices do not work.
2. Whole numbers and exact fractions with a fixed number of decimals, `%.2f` printed right. Averages work; some last digits differ from the real awk.
3. True floating point, written in whole-number steps and proved against a definition in Lean. The same answers as the real awk, but a project of its own: reading and printing (`%.6g`) are harder than adding.

1 can grow into 2 or 3 later: the number functions stand in one library, the interpreter only calls them.

## Specification
1. Text to words, words to a syntax tree (`inductive Expr`, `inductive Stmt`), about 200 lines. The hard corners are fixed here: `/` as division or pattern, values side by side, `a = b ~ c`, `print a > b` (refused), newlines as `;`.
2. A state (variables, arrays as lists of pairs, the line, its fields, the output) and an interpreter over the tree with a step limit, about 300 lines. A value is a number, a string, or a field that looks like a number; the comparison rules of POSIX hang on that.
3. **Theorem:** if the interpreter ends within its limit, the tool gives its output and status. If the limit is too small, nothing is claimed. The limit in the program is 2^40 steps, which no real run reaches.

`for (k in a)` has no fixed order in POSIX. I take the order in which the keys came in; the fuzzer sorts such output before comparing.

## Program
* A parser in one function with an explicit stack; it writes the tree as numbers into a buffer.
* One evaluator that calls itself on the parts of the tree, with one structure for the whole state.
* Strings lie in one long buffer, a value is where it starts and ends. After each line what is still needed is copied into a second buffer, and the two change places.
* Arrays: a hash table; the proof needs only "finds what was put in".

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
1. Spec and parser. The spec is run against the real `awk` before any proof (`fuzz.py --spec`).
2. The interpreter without arrays and patterns: numbers, strings, fields, `print`. Then its proof.
3. Patterns, `sub`, `gsub`, `split`, `match`.
4. Arrays, `for (k in a)`, `printf`.

It will be the largest tool so far: I expect about 1000 lines of program and three to four times as much proof (`sed`: 250 lines of spec).
Compared with: the `awk` on this machine, and a second one if there is one, because they differ in corners.
