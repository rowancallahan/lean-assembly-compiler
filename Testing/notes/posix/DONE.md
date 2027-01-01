# Where each tool stands against POSIX.1-2024

Each tool's theorem speaks of a Lean function. That nano's machine code does what nano reads in the tool's text is
`nano_theorem`. That nano reads THIS text as THAT Lean function is tested for all tools, and proved only for those marked so.

Last column, from `Testing/rflcheck` (branch keep_round1_rflcheck, `Testing/notes/RFL_CHECK.md`) run on this branch's tools:
"by rfl": every def is proved equal to nano's table by `rfl`; "after rewriting": some defs needed rewriting first; "only
tested": the check did not go through (its generated file uses `to` and `over` as keywords, or it crashed or ran out of
time). It is no proof that the tool is wrong. Even for the first two, that the text gives this table is computed by `#eval`,
not checked by the kernel. Run on 2027-01-01; a later change of a tool or of `lib/` is not covered until it is run again.

From the sheets in `tools/`. "complete" means the sheet has no line left open; it is not a proof of conformance. "system": all
that is left waits for the operating system (files, clock, terminal). All tools: C locale only, input held in memory (up to
1 MiB). The launcher (C) is not proved.

†: the tool's file operands (`dd`: `if=FILE`) are opened and read by the launcher, which gives the tool their bytes as its
stdin. The theorem says nothing about the operands. "complete" for these means the tool and the launcher together.

Above 1 MiB of arguments, files and stdin together: one line on stderr, nothing on stdout, status 1 (2: `grep cmp diff sort
awk patch test`; 3: `expr`), so an error and no wrong answer. This is the launcher, tested and not proved. The theorems say
nothing about such input. Every theorem is about inputs within the block sizes it names (`Fine`). "-" in the
third column: the theorem allows nothing but the one answer its `spec` gives, refusals included.

| tool | state | the theorem allows, besides the one right answer | text = function |
|---|---|---|---|
| asa † | complete | - | by rfl |
| awk | open: own functions, `-f`, assignment operands, `ARGC`/`ARGV`, `getline`, `nextfile`, `RS`, more of `printf`, `fflush`, `ENVIRON` | or "no room for texts", status 2 (`NoRoom`) | only tested |
| basename | complete | - | by rfl |
| cal | system: no operand: the current month (clock, time zone) | - | only tested |
| cat | system: `-u`: bytes written as they arrive | - | by rfl |
| cksum | complete | - | after rewriting |
| cmp | complete | - | only tested |
| comm | complete | - | after rewriting |
| cut † | complete | - | after rewriting |
| dd † | system: writing a file (`of=`), input errors, SIGINT | - | only tested |
| diff | system: directories, file times | any shortest way from the first file to the second | only tested |
| dirname | complete | - | by rfl |
| echo | complete | `echo_join`: output only, no status | by rfl |
| expand † | complete | - | after rewriting |
| expr | nearly: `:` takes no calculated number as pattern | a number beyond 64 bits: status 3; a pattern with too much room, a calculated pattern, `\( \)` on a calculated string: status 2 (in `spec`) | only tested |
| false | complete | - | by rfl |
| fold † | complete | - | after rewriting |
| gettext | open: message catalogues (`.mo` files, need the file system) | - | only tested |
| grep | open: back-references (waits; plan in BACKREF.md); `*?` and the like are refused | a pattern that takes too much room is refused (in `spec`) | only tested |
| head | system: a seekable stdin left behind the last byte used | - | only tested |
| iconv † | complete | - | only tested: the check ran out of time (over 5400 s); no def result, no mismatch shown or ruled out |
| join | complete | - | only tested |
| more † | open: over 255 files; to a terminal: nothing | - | only tested |
| ngettext | open: message catalogues (`.mo` files, need the file system) | - | only tested |
| nl † | complete | a `pBRE` that takes too much room is refused (in `spec`) | only tested |
| od † | open: `-t f` (exact printing of floating numbers) | - | only tested |
| paste | complete | - | only tested |
| patch | open: fuzzy placing, `-e`, `-N`, `-D`, several patches to one file, indented patches; changing files in place and several files only by the launcher | only the patch forms it names | only tested |
| pathchk | system: checks against the file system (without `-p`, and `-P` alone) | - | only tested |
| printf | complete | - | only tested |
| sed | open: back-references (waits; plan in BACKREF.md), `*?` and the like, text over two `-e` (waits for nano, LIMITS.md), escaped delimiter (needs the delimiter passed through the pattern reader), unreadable files, a script in which no expression has the group of a `\N` after `s//` is not refused at the start | too much room for patterns: status 1; a line too long: status 4 (both in `spec`) | only tested |
| sort † | system: `-o` (writing a file) | - | only tested |
| strings † | complete | - | only tested |
| tail † | system: `-f` on a file or FIFO that grows | - | after rewriting |
| tee | system: writing the files; output as it arrives | - | after rewriting |
| test | system: questions about files and terminals | - | only tested: no difference found, the method ends at the loop count 2^40 (`three`); passes with 5 |
| tr | complete | - | only tested |
| true | complete | - | by rfl |
| tsort † | complete | any order that keeps the pairs; which loops are reported | only tested |
| unexpand † | complete | - | only tested |
| uniq † | system: `output_file` operand | - | only tested |
| uudecode † | system: writing the file named in the data or by `-o`, with its mode | of wrong input in the old format: nothing is said | only tested: no difference found, the method ends at the loop count 2^40 (`start`); passes with 5 |
| uuencode † | system: the mode bits of the input file (always 644) | - | only tested |
| wc | complete | - | only tested |

Complete: 22. Complete but for the system: 13. Open: 8. Nearly: 1 (`expr`). Not POSIX utilities and without a sheet: bytesrev, glob, rot13, tr1,
upper.
