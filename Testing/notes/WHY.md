# `why`: a line and a reason when nano refuses

Design, 2026-12-29. Nothing here is proved or built yet unless it says so.

`why` is a second nano program: the text of the compiler (`self_S_input.txt` without its last line) plus one file `why.lean` with another `m`. Input: a program. Output: text, `accepted` or `line N: reason`. `B2.bin` and every theorem stay as they are.

**Two promises, tested on all pools:** (1) `why` says `accepted` exactly when the compiler gives code; it calls the same functions in the same order, up to and with code generation. (2) `N` is a line of the declaration that is at fault.

## How it finds the place
The compiler is a chain: layout `l10`, lexer `s10`, desugaring (12 stages), names, types, parser, number rule, ownership, code. After the lexer nobody knows lines.

| refused by | the place |
|---|---|
| layout, lexer | **exact.** Both walk over the bytes in one loop. `build.py` makes a copy of the loop from the compiler's own text by a few replacements (each must fit exactly once, or the build stops): the copy gives the byte where it stops |
| everything later | **cuts.** `why` works on the lexer's words, not on bytes. The same copied loop gives the byte of every word, so a word has a line |

**Cuts.** 1. *Which declaration:* the first k declarations with a trivial `m` behind them; the smallest k that is refused. 2. *Where in it:* a body is a tree of `let`, `if`, `match` whose leaves are results. Cut number j keeps the text up to leaf j and
puts a trivial value of the result type (`0`, `bnew`, `[]`, a tuple of them) for every later leaf. The first j that is refused shows the piece between two leaves: mostly one line. All stages run on the cut program, so the same way serves every stage,
also ownership, where the compiler itself keeps no position. 3. *Which word:* in that piece, by the kind of the refusal (below). The parser is a machine with a state; after it stops, the state holds the word where it stood.
If the result type is a structure or an enum, step 2 needs a value of it; first version: stop after step 1 and name the declaration's line.

Bodies before the declaration at fault are replaced by their trivial value too, so a run is short: about (declarations + leaves) runs on a few hundred words each.

## The kinds, first version
| refused by | the text says | met by |
|---|---|---|
| lexer | `a%b` / `a!=b` needs spaces: a word may not stand directly before `%` or `!` | accept_lost, wordtok |
| | nano does not know this sign; text and characters (`"..."`, `'a'`) are not supported | cli |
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
| | only the input can be read with `rd` and `len`; this list was built by the program | gpl-os, cli |
| code | too long: more than 262,143 instructions, or a def with too many variables | |
| last def | the last definition must be `def m (x : List UInt8) : List UInt8` | |

A refusal that fits no line gets the stage's general text. A reason is a guess from the stage and the word; promise 1 and 2 are not. Tests count how often only the general text comes.

## Size
The compiler's text again (about 690 KB of code) and an estimated 15 to 25 KB for `why.lean`. It is a file of its own, so the compiler does not grow.

## Tests
`why.py`: all pools of accept_cmp: promise 1 against `B2.bin`; promise 2 on programs with one planted error at a known line (undefined name, second use of a list, number without a type, word before `%`, wrong column, unknown sign): the line must be the planted one or in the same declaration, and it counts how often it is exact.
