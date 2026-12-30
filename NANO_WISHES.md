<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Where nano got in the way
Noted while writing `nano/step.lean` (235 lines), `nano/dir.lean`, `nano/list.lean`, `nano/path.lean` and `nano/pixels.lean`, with nano at 5850fd92. `step` and `pixels` were accepted at the first try, which took knowing the list in nano's `Testing/programs/cli/README.md`; `dir` was refused once (the shift, below). "Workaround" is what stands in our file.

| wanted | smallest example | what we did |
|---|---|---|
| read a list that was built | `def m (x : List UInt8) : List UInt8 := let o := put [] 1; put o (rd o 0)` | the program is called again and gets its own output as input ("phase" in the state). This costs a copy of everything for each pass, and phases that have nothing to do with the task |
| a list's length in front of it, before it is built | block of a tool: 4 bytes of length, then the words | every length is computed by a second function that walks the same way as the one that writes (`size1` and `word`, `wide` and `drw`), and the proof must show that they agree |
| two results of a function | where a page ends, and which lines it writes: `out` writes them, `stop` walks the same way once more for the place | a second function, and a theorem that both agree (`stop_eq`). The same as with lengths |
| text constants | `": no such file, or damaged"` | numbers with 8 letters each, `lit 8 x c 5 (p + 8) 0x656c69..`; made by a script, unreadable |
| a function that returns a list and has no use for the input | `cel`, `pad`, `p4` | `x` is handed along unused |
| records and enumerations as state | the state of the command line: phase, line, text, rows | offsets into one flat list, six `UInt64` arguments in every function (`s a d b g`) |
| a number on the left of a shift, in a comparison | `def m (x : List UInt8) : List UInt8 := if 8 ≤ rd x 0 >>> 2 then put [] 1 else put [] 0`; also with `<`, `==` and with brackets around the shift. `rd x 0 >>> 2 > 8` and `8 ≤ rd x 0 + 2` are accepted | written the other way round. The message is only "refused": finding it took a script that cuts the program after each definition, and ten small variants |
| a program that can say it has not enough room | `sort` of 111431 lines ends with status -2, whatever the lines are, and the output is lost; noticed late, when the machine halted | `drive` counts the lines before it starts `sort`. nano's list of tools does say it ("up to about 110,000 lines", `Testing/programs/cli/README.md`); we had not read it there. A theorem for the largest input of each tool would be better than a number in a table |
| a list may be used in one branch only, after `let` | `def m (x : List UInt8) : List UInt8 := let o := put [] 1; let q := put o 2; if rd x 0 == 0 then o else q`: `o` stands in one branch, `q` in the other, never both on one way | `q` in both. It came back while the program was changed for its proof (`if n == 0 then (if g x 32 < a then tell x 1 o else came x a q)`). Found in `drive.lean` by leaving out half of the text again and again: nano says only "empty output", without a place |
| a function called `none` | `def none (x : List UInt8) (o : List UInt8) : List UInt8 := put o 0` | another name, `fail`. The same silence |
| input above 1 MiB | a file of 1 MiB with our state in front of it | our limit for a file is 900000 bytes |

`nano/drive.lean`, 257 lines and 68 functions, is the first program here that has no text and no list to work on: it keeps 48 numbers and gives orders. nano refused it twice, for the two reasons in the table. What it would have liked: names for numbers (`def OUT := 0x200000` is a function of the input here), a record of numbers instead of cells `g x 17` that only a comment explains, and **an error with a line number**: finding each refusal took a script that cuts the text.

## What it cost in the proofs
`nano/step.lean` had 218 lines before `ls`, `nano/pixels.lean` 44. Theorem 1 took about 3300 lines of proof (`Cells`, `Output`, `Tape`, `Scan`, `Walk`, `State`, `Phases`, `Answers`, `Loop`, `Runs`, `Shown`, `Pixels`, `Drawn`); theorems 2 to 5, about the specification alone, 640.

| wanted | smallest example | what we did |
|---|---|---|
| no overflow side conditions for positions | `(a + b).toNat = a.toNat + b.toNat` | a bound by hand at each sum and product; one line of a letter in `pixels.lean` needs six of them (`cell_eq`) |
| a counter that is not a second argument | `def go : Nat -> ... \| 0, .. \| n + 1, .. if y < e then` | every loop is proved with the counter and the position, and the case "the counter ran out" shown to be impossible |
| status 1 for an empty output | `m x = []` ends with 1 in the status register, not 0 | our C took only 0 for success and stopped at an empty directory; a test found it. One line about it next to the calling convention would have been enough |
| the length of a list that the program made | `let t := lines ..; if len t ≤ room then ..` | `len` takes only the input. `nano/tree.lean` has to know how long its lines will be before it writes them: `size` computes what `line` then writes, and a theorem (`size_eq`) says that they agree. The same again in `nano/list.lean`, to stop before the limit: `siz`, `namS`, `fullS`, `lonS`, 13 lines, and `ent_count`. With `len o < 900000` for a list that is being built none of them would be needed |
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

## The proof tool (`Testing/trialexport`, cda6fcdf, later 22e13773)
In `check` mode it took all 23 programs as they are; no refusal. `sha256sum` (5.5 KB of text, 64 constants) took 100 to 160 s. What got in the way:

| wanted | smallest example | what happened |
|---|---|---|
| the kernel's check of a long text | `nano/step.lean`, 24 KB; 8 KB (`dir`) pass in 90 s | out of memory above 15 GB. The cause is the stage `desugars`, one theorem for 17 passes. Each pass on its own, with its result written out, takes the kernel at most 26 s and 5.5 GB for `drive.lean`; so `code/Reads.lean` (36 lines) replaces this one step by 17 theorems and one that puts them together (`ds_of`), and the kernel now checks both long texts, in 6 and 8 minutes, below 6 GB. nano's `TextCheck.lean` could do the same for every program |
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
