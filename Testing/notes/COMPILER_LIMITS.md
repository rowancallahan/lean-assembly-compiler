# How much of each construct the compiler takes

Compiler 3ead5591 (B2 752,884 bytes), native x86-64, 896 MB of work memory, 2026-12-30. Made with `Testing/nano/adv/limitlist.py` (texts up to 256 KB, one line per construct of `limits.py`) and `bigtext.py` (up to 1 MB).

**Is it always a clean stop?** Yes, in all that was tried: for each of the 73 constructs the first three sizes over the limit and 2, 3 and 4 times the limit are refused (status 1, no code) or stop with status -2 ("a list of the compiler is full"). No crash, no code, no other status; out of work memory (-1) no longer happens.
Every text of 8 KB to 1 MB that compiles has Lean's values (five from the older run without an answer from Lean).

**How the cause was found:** one table of the compiler is made smaller, one at a time (half as many places); the limit that falls with it hangs on that table.

| what a user sees, largest that compiles | the limit | where in the compiler | gone when lists grow? |
|---|---|---|---|
| brackets 2,045 deep; calls, `~~~`, `a - ( )`, chain of `\|>`, `if` in `then`, `put`: 1,023; `if` in a condition, chain of `∧` or `&&`: 681; `∧ ( )` 408; `\|\| ( )` 340; chain of `∨` or `\|\|` 1,020; a sum of 4,094 terms | 4,096 pieces of open work; a level needs 1 to 12 | parser, `d12`, test in `v1` | no: the tables lie at fixed places in one list |
| `if` in `else`, arms of one `match`, patterns in one arm: 1,365 | 4,096 finished pieces that wait, 3 per level | parser, `d4`, test in `v5` | no |
| `let`s one after another or nested, nested matches: 248; tuple 247; match on a pair, `let (c, d)`, `let`s with a match: 124; on an `Option` 48; parameters 250, of a loop 249; fields of a structure 20; constructors with a field 18 | 250 places in the frame of ONE function | code generator, `s < 251`, tests in `g38` and beside it | no: the place must fit into one machine instruction |
| 2,046 defs, whatever is in them | 2,048 defs, two of them not the user's | parser, `d2` | no |
| 61 constructors of an enum, 61 arms on them | a constructor's name in the compiler is one letter | types stage, `126 < bsize z` | no |
| 9 fields in one constructor | a rule: a field's number is one digit | `DotSpec` | no |
| structures inside one another 112 | status -2, one list of 2,097,152 numbers is full (probably: the names of the fields grow with every level) | types stage | probably |
| 2,813 structures, 2,065 enums | not found; none of the parser's seven tables | | not known |
| none up to 256 KB: letters of a name, digits, blank lines, spaces, sections | | | |

Raising a table costs memory in the parser and a change of its proof; only the frame's 250 places need other machine code.

**With growing lists (17853291)** status -2 is gone: of the 584 big texts 41 stopped with a full list before, now none. 134 compile, 392 are refused cleanly, 51 give no answer in 60 s, 7 stop with -1 because the 864 MB of work memory are used up (`fields` and `constructors with a field` in texts of 128 KB and more, which are far over their limits anyway).
Structures inside one another: 229 (112 before), then a clean refusal. The other constructs of the table that depend on lists, structures and enums, keep their limits (2,813 and 2,065), now also with a refusal.

**Building lists (5ebcbfc28)**, `buildlimits.py`, 18 forms. Over the limit always a clean refusal; up to it Lean's values (tried up to size 1,000).

| form | largest | the limit (by the size, not traced) |
|---|---|---|
| **elements in one list, `[1, 2, ..]`**, `a :: b :: ..`, `[a] ++ [a] ++ ..`, `i ++ i ++ ..`, `if` in `else` with lists | 246 to 249 | the frame's 250 places: every element becomes a `let` |
| `(.. ++ [1]) ++ [1]` | 124 | the same, two places a level |
| `let y := y ++ [1]` one after another | 80 | the same, three places each |
| `if` in `then` | 1,021 | open work |
| brackets around a list | 2,042 | open work |
| defs | 2,045 to 2,047 | 2,048 defs |

So a table of 256 bytes does not fit into one def; two halves joined by a def each do.
2,047 defs that walk a list take 5.4 s, twice as many 21 s: the time grows with the square of the number of defs.

**Forms that nano does not have at any size**, so no limit: three things in one `match`; a `match` in what is matched, or on a structure; a `let` inside a `let`'s value inside a `let`'s value; `(a, b).1`; `(⟨a, b⟩ : Q).x`.

**Slow, but it ends.** 51 of the 584 big texts give no answer in 60 s. Of 12 tried with more time, 11 end, each with a refusal; the 12th (1 MB of brackets) was stopped after about an hour, two and a half are expected.
The time grows with the square of the depth: brackets 128 KB 167 s, 256 KB 666 s, 512 KB 2,107 s. All texts of this kind are far over a limit above, but the limit is tested in the parser, and before it, in the rewriting stages, `t341` looks ahead from every opening bracket, and `t32` turns the operand before each `|>` around (seen in stack samples; the lexer and the parser take under 0.1 s).
A test of the depth in front of these stages would refuse them at once.

| | |
|---|---|
| nested `if` in the condition, 1 MB | 78 s |
| match on a pair, 512 KB | 104 s |
| loops with match, 1 MB | 147 s |
| `a - ( )`, 256 KB | 171 s |
| nested `put`, 512 KB, 1 MB | 220 s, 581 s |
| constructors of an enum, 1 MB | 235 s |
| chain of `\|>`, 256 KB | 312 s |

**Earlier compilers** (before lists were freed, 693,656 bytes) stopped with status -1 after 34 defs with a match, 30 structures or 15 enums in one program: work memory was used up. The version of this note before 2026-12-30 has their tables.

## Lean's own limits
nano accepts programs that plain `lean` refuses only because of two default settings of Lean: `maxRecDepth` (512, nesting) and `synthInstance.maxSize` (128, the search for `Decidable`; the message only says "failed to synthesize").
Smallest case found: 64 nested `∧` in one condition (63 are accepted). With the limits raised Lean accepts all 54 such programs of `lexgen.py deep`, with nano's values. `judge.py` excuses a program only if the first message can be such a
limit, Lean accepts it with raised limits, and the values agree; it prints how many it excused.
