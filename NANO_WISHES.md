<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Where nano got in the way
Noted while writing `nano/step.lean` (235 lines), `nano/dir.lean`, `nano/list.lean`, `nano/path.lean` and `nano/pixels.lean`, with nano at 5850fd92. `step` and `pixels` were accepted at the first try, which took knowing the list in nano's `Testing/programs/cli/README.md`; `dir` was refused once (the shift, below). "Workaround" is what stands in our file.

| wanted | smallest example | what we did |
|---|---|---|
| read a list that was built. **There since cdec48c6** | `def m (x : List UInt8) : List UInt8 := let o := put [] 1; put o (rd o 0)` | the program is called again and gets its own output as input ("phase" in the state). This costs a copy of everything for each pass, and phases that have nothing to do with the task |
| a list's length in front of it, before it is built. **There since cdec48c6:** build it, then `len`, then copy it | block of a tool: 4 bytes of length, then the words | every length is computed by a second function that walks the same way as the one that writes (`size1` and `word`, `wide` and `drw`), and the proof must show that they agree |
| two results of a function. **A mistake of ours: a pair, `List UInt8 × UInt64`, was always taken** (`test/wishes.py`) | where a page ends, and which lines it writes: `out` writes them, `stop` walks the same way once more for the place | a second function, and a theorem that both agree (`stop_eq`). The same as with lengths |
| text constants | `": no such file, or damaged"` | numbers with 8 letters each, `lit 8 x c 5 (p + 8) 0x656c69..`; made by a script, unreadable |
| a function that returns a list and has no use for the input. **There since cdec48c6** (`Bytes`) | `cel`, `ask`, `p4` | `x` is handed along unused |
| records and enumerations as state. **A structure with a list in it was taken too, we had not tried** | the state of the command line: phase, line, text, rows | offsets into one flat list, six `UInt64` arguments in every function (`s a d b g`) |
| a number on the left of a shift, in a comparison | `def m (x : List UInt8) : List UInt8 := if 8 ≤ rd x 0 >>> 2 then put [] 1 else put [] 0`; also with `<`, `==` and with brackets around the shift. `rd x 0 >>> 2 > 8` and `8 ≤ rd x 0 + 2` are accepted | written the other way round. The message is only "refused": finding it took a script that cuts the program after each definition, and ten small variants |
| a program that can say it has not enough room | `sort` of 111431 lines ends with status -2, whatever the lines are, and the output is lost; noticed late, when the machine halted | `drive` counts the lines before it starts `sort`. nano's list of tools does say it ("up to about 110,000 lines", `Testing/programs/cli/README.md`); we had not read it there. A theorem for the largest input of each tool would be better than a number in a table |
| a list may be used in one branch only, after `let` | `def m (x : List UInt8) : List UInt8 := let o := put [] 1; let q := put o 2; if rd x 0 == 0 then o else q`: `o` stands in one branch, `q` in the other, never both on one way | `q` in both. It came back while the program was changed for its proof (`if n == 0 then (if g x 32 < a then tell x 1 o else came x a q)`). Found in `drive.lean` by leaving out half of the text again and again: nano says only "empty output", without a place |
| a function called `none` | `def none (x : List UInt8) (o : List UInt8) : List UInt8 := put o 0` | another name, `fail`. The same silence |
| input above 1 MiB | a file of 1 MiB with our state in front of it | our limit for a file is 900000 bytes |
| addresses above 4 GiB for a compiled program on x86-64 | any program: `C_correct_nanoX86` in `Testing/x86/X86K/XTop.lean` has the condition `hwin : 2 ^ 31 ≤ M.ramStart`, and `XSem.lean` has `ramEnd ≤ 2 ^ 32`. The code comes by way of RISC-V, and the bound of the work memory (`Nano/Run/RunsDef.lean`) looks only at places between these two | our window lies in the third gigabyte, where a firmware may have its own things; so under our tables it must not run, not even for an NMI |

`nano/drive.lean`, 257 lines and 68 functions, is the first program here that has no text and no list to work on: it keeps 48 numbers and gives orders. nano refused it twice, for the two reasons in the table. What it would have liked: names for numbers (`def OUT := 0x200000` is a function of the input here), a record of numbers instead of cells `g x 17` that only a comment explains, and **an error with a line number**: finding each refusal took a script that cuts the text.

## From the shell (`nano/parse.lean`, 270 lines, with cdec48c6)
**What went well:** a function may call itself several times, also in the middle, and give a pair; so the grammar of the shell is one function, `go`, with a number for the rule (nano has no functions that call each other). 4,000 deep and 60,000 bytes: no trouble, 0.01 s. `why` named the line of each refusal; before, finding it took a script.

| wanted | smallest example | what we did |
|---|---|---|
| a calculated number of steps for a loop | `f (len' x + 4) x 0`, `f (4 * len' x) x 0`: refused. `why`: "this does not fit together: another type, or more or fewer arguments, or a word is missing"; in `parse`, where the result is a pair, "`o` is not known here". `f (len' x) x 0` and `f 4000 x 0` are accepted | a fixed 4000, also in the specification |
| functions that call each other | `pipeline`, `command`, `branch`, `chain`, `list` in `spec/Shell.lean` | one function with a number `k`, 95 lines in one piece |
| sums over a word: which of five things came out | `(o, 2 * 2^32)`: a result that is a place in the text, or a message | places are below 2^32, messages above; `if 4294967296 ≤ a then (o, a) else` 14 times |
| nano's proof tool (`trialexport`) on `let (t, r) := lex ..; .. go 4000 t ..` | no small one found: four tries of 15 lines pass. With `parse` as it is, written out in `m`: more than 12 GB, stopped, also with 100 in place of 4000. With `go 4000 ..` as a function of its own with nothing else in it: 16 s | the function `all` in `nano/parse.lean` |

## What it cost in the proofs
`nano/step.lean` had 218 lines before `ls`, `nano/pixels.lean` 44. Theorem 1 took about 3300 lines of proof (`Cells`, `Output`, `Tape`, `Scan`, `Walk`, `State`, `Phases`, `Answers`, `Loop`, `Runs`, `Shown`, `Pixels`, `Drawn`); theorems 2 to 5, about the specification alone, 640.

| wanted | smallest example | what we did |
|---|---|---|
| no overflow side conditions for positions | `(a + b).toNat = a.toNat + b.toNat` | a bound by hand at each sum and product; one line of a letter in `pixels.lean` needs six of them (`cell_eq`) |
| a counter that is not a second argument | `def go : Nat -> ... \| 0, .. \| n + 1, .. if y < e then` | every loop is proved with the counter and the position, and the case "the counter ran out" shown to be impossible |
| status 1 for an empty output | `m x = []` ends with 1 in the status register, not 0 | our C took only 0 for success and stopped at an empty directory; a test found it. One line about it next to the calling convention would have been enough |
| the length of a list that the program made. **There since cdec48c6** | `let t := lines ..; if len t ≤ room then ..` | `len` takes only the input. `nano/tree.lean` has to know how long its lines will be before it writes them: `size` computes what `line` then writes, and a theorem (`size_eq`) says that they agree. The same again in `nano/list.lean`, to stop before the limit: `siz`, `namS`, `fullS`, `lonS`, 13 lines, and `ent_count`. With `len o < 900000` for a list that is being built none of them would be needed |
| a program that goes on from another one | `nano/dir.lean` uses 11 functions of `fat.lean` | the build puts `fat.lean` without its `m` in front. The proof uses `fat`'s lemmas as they are: this part went well |
| the same prelude for all programs, as a library | `rd`, `put`, `size4` stand in front of each program | `spec/tools.sh` cuts them out of nano's files, so that a proof can speak about two programs |

## `hex` and `sha256sum`
The compiler refuses a program with no output and no word about the place or the reason: `a0 = 1 (ok, empty output)`. Both refusals of `sha256sum` were found by cutting the program into halves.

| wanted | smallest example | what we did |
|---|---|---|
| a product in front of a shift, as in Lean | `8 * a >>> k` in place of `(8 * a) >>> k`: Lean takes both, nano only the second | brackets |
| a buffer that is read again inside a chain of writes | `bset (bset w 0 (bget w 0 + a)) 1 (bget w 1 + a)`; one `bset` with a `bget` inside passes | first eight `let a1 := low (bget w 64 + a)`, then eight `bset` |
| words of 32 bits | `rot`, `+` modulo 2^32 | `low` after each sum, `rot` with two shifts; in the proof 15 lemmas that this is `UInt32` (`proofs/Hashing.lean`) |
| a table of constants | the 64 constants of SHA-256 | `key`: a tree of 63 `if`, 5.3 KB of code |
| 11 values that change in a loop | `rounds n x (t + 1) (low (p + q)) a b c ..` | passes as it is, and is fast: 900000 bytes in 0.15 s |
| a name of more than 8 letters | `sha256sum` against one number of 64 bits | the first letter on its own, then eight |

What went well: `lines`, `numbers`, `letters` of `hex` and the whole of SHA-256 were proved in one sitting, 98 and 277 lines, with nano's lemmas about `Seg`.

## `cmp`, `du` and `help`
All three were accepted, once the texts in them were numbers.

| wanted | smallest example | what we did |
|---|---|---|
| **text constants**, the largest loss by far | `help` is one text of 912 bytes. Wanted: `def m (x : List UInt8) : List UInt8 := txt "help: this list"` | `nano/words.py` writes 15 functions with 114 numbers, `lit 8 x 0x6620656874203a45 (lit 8 x ..`, last letters first; 5 KB of text that nobody can read, 17 KB of code for 912 bytes. That it is the right text is a theorem (`words_text`), checked by evaluation |
| two results of one walk over a line | `du`: where the digits end, and the number | `digits` finds the end, `number` walks again |
| compare a place with a constant text | `du`: does the line end with `/\x2e/ not looked into`? | three numbers, three `here`, and lemmas that the pieces are the text (`piece`, `back_eq`) |
| four counters in a loop, of which one goes up | `go n x j e b (f + 1) d r` in one branch, `go n x j e b f (d + 1) r` in the other: four calls | one call with four `if` inside its arguments |

## The proof tool (`Testing/trialexport`, cda6fcdf, later 22e13773 and cdec48c6)
In `check` mode it took all 23 programs as they are; no refusal. `sha256sum` (5.5 KB of text, 64 constants) took 100 to 160 s. What got in the way:

| wanted | smallest example | what happened |
|---|---|---|
| the kernel's check of a long text | `nano/step.lean`, 24 KB; 8 KB (`dir`) pass in 90 s | out of memory above 15 GB. The cause is the stage `desugars`, one theorem for 18 passes (17 before cdec48c6). Each pass on its own, with its result written out, takes the kernel at most 26 s and 5.5 GB for `drive.lean`; so `code/Reads.lean` (36 lines) replaces this one step by 18 theorems and one that puts them together (`ds_of`), and the kernel now checks both long texts, in 6 and 8 minutes, below 6 GB. nano's `TextCheck.lean` could do the same for every program |
| `gen` mode for programs that `check` takes | a loop with `b n x (i + 1) (if i == 3 && i < 9 then put o 1 else o)`; without the `&&` it passes. Found in `bar` of `nano/pixels.lean` and `caps` of `nano/path.lean` | "nano's front end rejects the generated text: num" |
| a theorem about functions that are already in a module | `nano_prove` after `import ProgramStep` | "no Lean def for nano's `dash`": it looks only at functions of the same file. `code/Same.lean` proves that its copy is ours |
| a number for the work memory | `spaceC`, the exact threshold, is defined by the run of a model; there is no way to get a number for all inputs | `code/Space.lean`: a checker on the parsed program and the theorem that it is right (`work_memory`), 340 lines. It takes our 12 programs with `reads` as they are. It knows nothing about ours, and would fit into nano |
| the capacity of lists | `NoCap src x` | `code/Grow.lean`, 368 lines, checks a table that says how long each function's list gets, as a sum of its arguments, and proves `NoCap` from it: one row for each function, seconds for `fat` and `path`. It fits only where the length grows by a fixed amount for each round. `cat` (the sizes stand in the input) and `dir` (a chain that ends has no cluster twice) needed 60 and 230 lines by hand. **The better rule was found last** (`code/Keep.lean`, 266 lines): a program that makes nothing but its output, and only makes it longer, has no list longer than its output; so `NoCap` follows from the length of the output alone. 19 of our 23 programs are of this kind, `step` and `drive` among them, checked from two lists of functions. `fat` and `dir` throw a list away, `sha256sum` has a `Buf` of 72 numbers, `sort` one with the lines (140 lines by hand). With this rule in `nano_prove`, `NoCap` could be replaced by "the output is at most 2^21 bytes" for most programs, with nothing to write. The tool could make the tables itself. It writes a derivation of `Ev` for each program; one of `Cap.Ev`, with the lengths as open goals, would save most of the rest |
| a function `@` | `let k : UInt64 := if ..` | gives the program a further function `@`, the identity. Harmless, but a table of all functions does not know it, and the message is only "false" |
| an error message when memory runs out | the same | `prove.sh` prints only "FAIL prove: exit" and the warnings; the panic stands in the middle of a line of the log |

## nano's proof for x86-64, used from outside (`Testing/x86/X86K`, cda6fcdf)
The base of the newest start is machine code that calls nano's programs, proved on the same model. `CompileOutcome` was the right statement for it: it says what *every* run does, also one that has not enough room, so that "the program gives up" is a theorem and not an assumption. What got in the way:

| wanted | smallest example | what we did |
|---|---|---|
| the theorem for a machine with more in its memory than one program | the caller's own code: `returnAbsent` wants nothing at the address to return to | `code/Part.lean`: a run on a part is a run on the whole. New, needs only nano's `Spec` and Kraken, written so that it can go into nano |
| that a run neither gains nor loses memory | after a call: is the work memory still there? The theorems speak of the bytes outside of it only | the same file, `Of.runs` |
| `mov r64, imm64` in the library of instructions | `48 B8 ..`: the decoder knows it, the library has no lemma, because the compiler does not write it | `i_num` in `code/Bytes.lean` |
| nano's library and a program's own theorems in one file | `import Nano.Main.Prelude` beside a copy of the prelude: "environment already contains `len'`" | all proofs are checked a second time over nano's compiled prelude (`code/base.sh`), four minutes. Names in a namespace would save this |
| theorems about two programs in one file | the proof tool calls every program `NanoUser` | one file for each; the last step, 23 statements into one structure, is left to the reader |
| what a compiled program means, as a function | `Sem κC p x`, with `pOf`, `memoryNeeded` | `semOf` in `code/Sem86.lean`, and `gives_of`: with the tool's `computes` and `reads` it is our function |

An assembler in Lean (`start/base.lean`, 60 lines) with proofs over its instructions instead of its bytes (`proofs/Machine.lean`, `code/Bytes.lean`) could serve nano as well: for its own start code and for calls between programs. That would be new text for the Apache repository, not a copy from here.

## The rebuild with nano cdec48c6, 2026-12-30
Before: 22e13773. New in nano: `rd` and `len` of a list that the program built, `Bytes` for a function without the input, structures and pairs with `Nat`. It does not free memory yet. No program was rewritten.

**The code of all 23 programs is the same, byte for byte**, also the image for the firmware; so are size, instructions and memory. `test/wishes.py` tries the smallest examples of this file: 8 of 14 are accepted now; the old nano took two of these 8 already. Still refused: a number on the left of a shift in a comparison; one list in one branch and another in the other; `8 * a >>> k`; a buffer read inside a chain of writes; text constants; a function called `none`.

Memory is the proved bound for every input (`work_memory`); 16777216 of it is one list of 2^21 words. Workarounds: what the program would not need now, read from the texts and not tried.

| program | bytes of code | memory | no longer needed |
|---|---|---|---|
| `step` | 95868 | 16779503 | the largest gain. `phase`: a line with several commands is one start of `step` for each; with `rd` of a built list the steps that need nothing from outside (`begin`, `named2`, `ls`, `fresh` and then `show1`) can follow each other in one start. `size1` in front of `word`: `len` of the block. `x` only handed on in `ask`, `byt`, `cel`, `dash`, `lit`, `num`, `p4`, `twice` |
| `drive` | 79151 | 16777999 | `x` only handed on in 15 functions (`ce`, `cp`, `nxt`, `run`, ..). Nothing else: it builds no list that it would read |
| `list` | 31068 | 16778727 | `siz`, `namS`, `fullS`, `lonS` and the argument `z`: `len o`. `x` only handed on in `chr`, `lit`, `uch` |
| `dir` | 28114 | 33554719 | `dry`, the walk before the writing: `len o` could stop a loop. The answer is another list then, and the long one is thrown away: also better with freed memory |
| `path` | 26564 | 16778727 | `x` in `lit` |
| `tree` | 18424 | 16777631 | `size` and `sum`: build the line, then `len`; if it does not fit, the shorter list has to be there still, so this pays only with memory that is freed. `x` in `lit`, `stop` |
| `help` | 17478 | 16777519 | `x` in all 17 functions with the text |
| `du` | 17638 | 16778719 | `x` in the 5 functions with texts |
| `cmp` | 14445 | 16778639 | `x` in the 10 functions with texts |
| `pixels` | 9767 | 16777703 | `x` in `dot` |
| `hex` | 5664 | 16777599 | `x` in `place`, `two` |
| `sha256sum` | 25260 | 33555255 | `x` in `hexa`, `rounds`, `zeros` |
| `once` | 2611 | 16777303 | none |
| `swap` | 1755 | 16777423 | none |
| `fat` | 20012 | 33554711 | nano's own text |
| `cat` | 3672 | 16777431 | nano's own text |
| `echo` | 1559 | 16777399 | nano's own text |
| `grep` | 23910 | 16778839 | nano's own text |
| `head` | 14057 | 16777463 | nano's own text |
| `sort` | 22702 | 33554807 | nano's own text |
| `strings` | 14338 | 16777535 | nano's own text |
| `tail` | 16611 | 16777575 | nano's own text |
| `wc` | 19239 | 16778775 | nano's own text |

Of the proofs two files needed a change: `code/Reads.lean`, because nano's reader has one stage more and wants a text to begin with a declaration; `code/Sem86.lean`, because `ev_sem` has a new condition (`κC < 2 ^ 64`).

What stays: text constants (`help`, `cmp`, `du`, the messages of `step`), the counter as an argument, input up to 1 MiB, bounds at each sum.

## Nineteen of nano's own tools on the screen (cdec48c6)
| wish | smallest example | what happened |
|---|---|---|
| the proof tool must not take words away | `structure Chr where`, `  c : UInt64`, `  to : UInt64` | `tr` compiles, but in `check` mode its text is not read: `unexpected token 'to'`. `Nano/Base/Enum.lean` has a tactic with `" to "` in its syntax, and with this every `to` is a keyword where it is imported. So `tr` is not here yet |
| `check` in less memory | `od` (32 KB of code), `cut` (28 KB) | with the text as a proof they need more than the 12 GB that `prove.sh` allows, where two run at a time; with `NANO_TEXT=skip` and our own reader of the text (`code/Reads.lean`) both pass, `od` in 147 s |
| a tool's proof should also hold in a namespace | `_root_.one` in `proofs/test.lean`, and `theorem IsAt.one` in it, used as `h.one` | all tools stand in one Lean file here, each in its own namespace, because their names are the same (`m`, `spec`, `go`); `spec/tools.sh` changes these two names |
| the capacity of lists by itself | any of the nineteen | the table for `Keep.lean` follows from the heads of the functions: `code/room.py` writes it, without a person, for all but the ones with buffers. So nano could prove by itself: "if the output is short enough, no list on the way was too long" |
| nothing is thrown away before the end | `go` in `tools/printf.lean`: a wrong number after some rounds gives `put [] 1` | what was written so far is gone, so its length is not bounded by the output: `printf 'xxx..%d' 1 2 3 .. z` grows with the square of the input and answers with one byte. For the capacity of lists the words need a bound, which the screen has (a line of 200 bytes) but nano's theorem does not know. So `printf` waits for the shell, and so does `tr`: a set like `[:alpha:][:alpha:]..` makes 256 numbers of 9 bytes |
| a theorem that says which output | `tsort` | several orders are right, and the theorem says that the output is one of them. The specification of the screen is a function, so `tsort` waits too |

## `shell` and `call` for the new nano (c472249e: lists that grow, structures, texts)
About 1000 lines, compiled on 2026-12-30. Lists that can be read again, structures and texts made them about half as long as they would have been. No wrong code was met: 259,150 pictures as the specification. Each refusal here came without a line and without a reason; a script had to try one definition after the other.
| wish | smallest example | what happened |
|---|---|---|
| **a refusal says where** | any of the rows below | the output is empty, and that is all |
| names that cannot be used | `def set (a : UInt64) : UInt64 := a + 1`; the same with `given` | refused; as `store` accepted. Either let them pass, or have a list of these names |
| the fields behind `with` in any order | `{ s with b := 1, a := 2 }` when the structure has `a` first | refused; `{ s with a := 2, b := 1 }` accepted |
| a list behind a structure | `def f (s : S) (w : Bytes) : UInt64 := s.a + len w`, S with a number and a list | refused; `(w : Bytes) (s : S)` accepted |
| larger structures | a structure of 24 numbers and `def f (s : S) : S := { s with a0 := s.a1 }`; or 20 numbers and 3 lists | refused; 16 numbers and 3 lists accepted. `call` keeps 12 numbers and 3 lists, and what it knows of a tool is a plain list of numbers with names for the places |
| a structure without its price | `call` | 387 KB of x86-64 for 500 lines: each call hands over all 15 fields |
