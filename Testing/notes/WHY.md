# `why`: a line and a reason when nano refuses

Built 2026-12-29 (`Testing/nano/why`: `build.py`, `why.lean.in`, `test.py`, `cases.txt`). Nothing about it is proved.

    python3 Testing/nano/why/test.py OUT [DIR ..]     # builds OUT/why.bin (RISC-V) and OUT/why.x86, and tests them
    Testing/nano/why/why.sh OUT PROGRAM.lean

`why` is a second nano program: the text of the compiler (`self_S_input.txt` without its last line) plus one file `why.lean` with another `m`. Input: a program. Output: text, `accepted` or `line N: reason`. `B2.bin` and every theorem stay as they are.

**Two promises, tested on all pools:** (1) `why` says `accepted` exactly when the compiler gives code, but for a program whose code is too long; it calls the same functions in the same order, up to and with ownership. It has no code generator (62 KB): `why.sh` runs the compiler first, and if `why` then finds nothing, the code is too long. (2) `N` is a line of the declaration that is at fault.

## How it finds the place
The compiler is a chain: layout `l10`, lexer `s10`, desugaring (12 stages), names, types, parser, number rule, ownership, code. After the lexer nobody knows lines.

| refused by | the place |
|---|---|
| layout, lexer | **exact.** Both walk over the bytes in one loop. `build.py` makes a copy of the loop from the compiler's own text by a few replacements (each must fit exactly once, or the build stops): the copy gives the byte where it stops |
| everything later | **cuts.** `why` works on the lexer's words, not on bytes. The same copied loop gives the byte of every word, so a word has a line |

**Cuts.** 1. *Which declaration:* the smallest k so that the first k declarations with a trivial `m` behind them are refused (bisection; earlier bodies stay whole, because ownership reads them). 2. *Where in it:* a body is a tree of `let`, `if`, `match` whose leaves are results.
Cut number j keeps the first j places and puts a trivial value of the result type (`0`, `bnew`, `[]`, a tuple, a structure of them) for every later result. A cut counts as refused only if the stage is not later than the one that refuses the whole: a cut can be refused by ownership only because it is cut.
3. *Which word:* the word is written another way, and if the declaration is then accepted, it was this word: a list as `[]`, a number as `bsize bnew`, `rd o` as `bget bnew`. A name that nothing before it binds is found by looking.
Memory: `bget (bpush bnew a) 0` frees all that `a` used, so any number of runs fits into the memory of about one (up to 900 MB).

## The kinds, first version
| refused by | the text says | met by |
|---|---|---|
| lexer | `size%8` / `a!=b` needs spaces: a word may not stand directly before `!`, one of 4 or more letters without a digit not before `%` | accept_lost, wordtok |
| | nano does not know this sign; a text or a character in a form that nano does not take (`TEXTS.md`); the 63rd constant text | cli |
| | this word is one of Lean's own and cannot be a name | gpl-os (`none`) |
| | a number of 2^64 or more; a comment without end | |
| layout | the line starts too far left / the parts of this `match`, `if` or `let` are not below each other | |
| start | a program starts with `def`, `structure` or `inductive`; nano has no `import`, `open`, `theorem` | cli |
| desugaring | `match` on a list (`[]`, `::`) or a form of `match` that nano does not have | cli: 33 of 35 tools |
| | a comparison mixes `&&` with `∧`; a `fun` where nano has none; a `_` that is no name | |
| names | `f` is a name of Lean's library or of nano's: choose another one | gpl-os |
| types | no such field or constructor; a field that `none` leaves out has a `Buf` or a list | accept_lost |
| parser | `x` is not known here; it is defined later, in line M; it has other arguments; another type is needed here | |
| number rule | nano cannot see the type of this number: write `let v : UInt64 := ...`, or the number on the right side of the comparison | gpl-os (`8 ≤ a >>> 2`), OWNER_REVIEW |
| ownership | the list `o` was given away in line M and is used again here | gpl-os (`let q := put o 2; if .. then o else q`) |
| | `rd` and `len` read a list, `bget` and `bsize` a `Buf` | gpl-os, cli |
| `List UInt8` or `Bytes` | `f` gets a list that the program built: write `Bytes` for its first `List UInt8` / `f` gets the input: write `List UInt8` for `Bytes` / it gets both: write it twice (`READ_BUILT.md`). Found by trying: the parser takes the program when that def is read the other way, or is there twice | gpl-os, cli |
| code | `f` needs 251 places for its variables, at most 250: read from the parser's words, no cuts; `f` holds 251 values at once in one expression, at most 250: from the code generator's own width pass (`g52`); all constant texts together over about 7,900 bytes; more than 262,143 instructions (`why.sh`) | cli |
| last def | the last definition must be `def m (x : List UInt8) : List UInt8` | |

A refusal that fits no line gets the stage's general text. A reason is a guess from the stage and the word; promise 1 and 2 are not. Tests count how often only the general text comes.

## Size and time
`why.bin` 853 KB, 57 KB more than the compiler (2026-12-30; 924 KB with the code generator, unused defs and texts in pieces of 8 bytes); `why.lean.in` 556 lines. A small program: 0.1 s native, 0.7 s in `nanorun`. The compiler and `why` themselves (306 KB of text) with one unknown name: 3.3 s native.

## Tests
`test.py` (gate step `why`, x86-64 only): `accepted` exactly when `B2.bin` gives code, on all pools; `cases.txt`, programs with their exact text; one mistake planted in an accepted program (unknown name, word left out, doubled or exchanged, sign, column, `%`, number too big, list used twice): the line must be in the declaration with the mistake. Three wrong `why`s must be found.

## What it does not do
* When the compiler runs out of work memory (status -1), `why` does too, and has no line: `why.sh` says so. Since lists are freed (2026-12-30) no short program is known that does it: 937 enums fit into the 896 MB of the native runners, before 14.
* Several mistakes: it names the first one only.
* "does not fit together" is the text for a wrong type or a wrong number of arguments; it names the line, not the word.
* With a mistake in the head of a definition by cases the line may be the one with `def`.
* **Open:** a program whose frees the ownership check refuses is compiled without them. Its value is right, but it gives no memory back, and `why` says only `accepted`. It should say one line more:
  `accepted, but compiled without giving memory back`. How to ask: `(C.w31 1000 a bnew 1).2 = 1` for the program `a` that goes into `o41`. No such program is known: the gate step `nofallback` asks for every program that a step has accepted.
