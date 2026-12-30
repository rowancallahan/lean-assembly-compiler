<!-- SPDX-License-Identifier: GPL-2.0-only -->
# What building the shell takes
**An estimate, nothing is built.** Written 2026-12-30, before the start. Times were measured under Linux with the compiled programs; the numbers of lines are guesses from what is there (`step`: 279 lines of nano, about 3300 of proof for theorem 1).

## Parts
Not all of it in `step`: that is the largest text already, and the kernel's check of a text grows fast (`NANO_WISHES.md`). Three new programs, and `step` runs what they give.

| part | what it does | nano | proof |
|---|---|---|---|
| `parse`, **done** | the typed lines become a tape, or a refusal, or `more`. nano's functions may call themselves twice, so it needs neither a stack of its own nor jumps | 200; became 270 | 1800: became 2400, up to "the tape is that of the tree" |
| `glob`, new | the text of a directory and a pattern become words; `sort` puts them in order; a name with `-` stops | 60 | 300 |
| `label`, new | a file's name in front of the lines of `grep`, `==> A <==` for `head` and `tail`, the names and the last line of `wc` | 80 | 500 |
| `step` | follows the tape: variables, status, `&&`, `\|\|`, jumps, the 1,000; one line above each output | +150 | 1700, much of it in `Phases`, `Runs`, `Shown` as they are now |
| `drive`, base | 26 programs instead of 23; the work of a script is added up | +20 | 300 |
| `Session.lean` | uses `Shell.read` and `Shell.run` | | 400 for the theorems below |

About 500 lines of nano and 5000 of proof, a third of what the branch has. `grep` and the others stay as they are in nano: `step` starts them once for each file, so `grep rent *` with 40 files counts as 40 tools.

## Theorems
1. **A file never runs** (new, of its own): for all disks and all keys, the name of every tool that ran stands, letter for letter, in the text that was typed. `read` does not even get the disk; what is to be proved is that `run` adds none. With it: no word that a `*` found begins with `-`.
2. **`neighbours`**: two lines of output that stand next to each other do so in the output of *one pipeline*, no longer of one typed line. True because the line above each output has a bar of its own. Without that line it would be false.
3. **`trusted_screen`** keeps its wording; `session` in it means more.
4. **At most 1,000 tools** for each script (new). `it_comes`, `goes_on` and `never_stops` stay, with new bounds.
5. **Not a theorem:** that it is what bash does. Tested only (`test/shell.py`).

## The 1,000 tools are no limit in time
| 1,000 times | time |
|---|---|
| a small tool, `echo` or `wc` of one line | 2 s |
| `cat` of 900000 bytes | 13 s to 40 s |
| `sort` of 99000 lines | 3 to 5 1/2 minutes |
| a path on a bad disk, which may take 10 s | almost 3 hours |

Meanwhile nothing is shown and no key is seen, so nobody can stop it. (Today a line can name about 95 files, so a bad disk can already take a quarter of an hour.) **Proposal: besides the 1,000 a limit for the work of the whole script**, with the estimate that `drive` already keeps for each path: about 30 s, then it stops and says so.

## Limits of nano
- **Input of a program, 1 MiB.** `step` gets its state each time: the last output, up to 900000 bytes, the rows, 60000. What is left for tape, variables and the words of a `for` is about 80000. **Proposal: 60000 bytes for all of them together**, that is some 4500 names; with more, `*` stops and says so.
- **No stack, no records:** the tape has jumps, and the state of loops is a list in the state, copied in each pass.
- **A built list cannot be read:** each pass copies up to 1 MB, about 1 ms. New lists and freed memory would save most phases of `step`; so first the new nano, as ordered.
- **Checking the text of `step`:** `drive` took up to 5.5 GB. `step` with 430 lines may need the passes cut finer. This is the risk that I know least about.

## Order
`Session.lean` and its theorems (the owner can read them early); `parse`; `glob` and `label`; `step`; the tests: bash against the real programs, two thirds hostile, planted mistakes. My guess for all of it: 8 to 12 hours of my work, a third of it `parse`.
