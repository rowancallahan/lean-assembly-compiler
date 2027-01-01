# Where each tool stands against POSIX.1-2024

Each tool's theorem speaks of a Lean function. That nano's machine code does what nano reads in the tool's text is
`nano_theorem`. That nano reads THIS text as THAT Lean function is tested for all tools, and proved only for those marked so.

`proved*`: `Testing/rflcheck` (branch keep_round1_rflcheck, `Testing/notes/RFL_CHECK.md`) proves it from the table nano
reads; that the text gives this table is computed by `#eval` there, not checked by the kernel. Marked only where the tool's
file and its `lib/` files are byte for byte those of that branch today; any change makes it `tested` again.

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
| asa † | open: file operands, `--`, diagnostics, unreadable stdin | - | proved* |
| awk | open: own functions, `-f`, assignment operands, `ARGC`/`ARGV`, `getline`, `nextfile`, `RS`, more of `printf`, `fflush`, `ENVIRON` | or "no room for texts", status 2 (`NoRoom`) | tested |
| basename | complete | - | proved* |
| cal | system: no operand: the current month (clock, time zone) | - | tested |
| cat | system: `-u`: bytes written as they arrive | - | proved* |
| cksum | complete | - | tested |
| cmp | complete | - | tested |
| comm | complete | - | proved* |
| cut † | complete | - | proved* |
| dd † | open: `conv=ascii ebcdic ibm` | - | tested |
| diff | open: `-b`, `-c`/`-C` | any shortest way from the first file to the second | tested |
| dirname | complete | - | proved* |
| echo | complete | `echo_join`: output only, no status | proved* |
| expand † | complete | - | tested |
| expr | nearly: `:` takes no calculated number as pattern | a number beyond 64 bits: status 3; a pattern with too much room, a calculated pattern, `\( \)` on a calculated string: status 2 (in `spec`) | tested |
| false | complete | - | proved* |
| fold † | complete | - | tested |
| gettext | open: `-d`, `-e`, `-E`, `-s`, `-n`, `--`, diagnostics | - | proved* |
| grep | open: back-references (waits; plan in BACKREF.md), `-f`, `-s`; `*?` and the like are refused | a pattern that takes too much room is refused (in `spec`) | tested |
| head | system: a seekable stdin left behind the last byte used | - | tested |
| iconv † | open: `-c`, `-s`, `-l`, default codeset, file operands, diagnostics, unreadable stdin | - | proved* |
| join | complete | - | tested |
| more | open: not to a terminal: heading added, `-s` and other options, `MORE`, `--`, unreadable files, over 255 files | - | tested |
| ngettext | open: `-e`, `-E`, `-d`, `--`, how `n` is read, diagnostics | - | proved* |
| nl † | complete | a `pBRE` that takes too much room is refused (in `spec`) | tested |
| od † | open: `-t f`, the `+offset` operand | - | tested |
| paste | complete | - | tested |
| patch | open: fuzzy placing, `-c`, `-e`, `-R`, `-N`, `-l`, `-D`, `-i`, several patches, indented patches, diagnostics | only the patch forms it names | tested |
| pathchk | system: checks against the file system (without `-p`, and `-P` alone) | - | tested |
| printf | complete | - | tested |
| sed | open: back-references (waits; plan in BACKREF.md), `-f`, `*?` and the like, text over two `-e` (waits for nano, LIMITS.md), escaped delimiter (needs the delimiter passed through the pattern reader), unreadable files, a script in which no expression has the group of a `\N` after `s//` is not refused at the start | too much room for patterns: status 1; a line too long: status 4 (both in `spec`) | tested |
| sort † | system: `-o` (writing a file) | - | tested |
| strings † | complete | - | tested |
| tail † | system: `-f` on a file or FIFO that grows | - | tested |
| tee | system: writing the files; output as it arrives | - | proved* |
| test | open: `<` `>`, the name `[`, diagnostics | - | proved* |
| tr | complete | - | tested |
| true | complete | - | proved* |
| tsort † | complete | any order that keeps the pairs; which loops are reported | tested |
| unexpand † | complete | - | tested |
| uniq † | system: `output_file` operand | - | tested |
| uudecode † | open: base64 with stray characters, diagnostics | says only that `uuencode` output comes back | tested |
| uuencode † | open: file operand, diagnostics, unreadable stdin | - | tested |
| wc | complete | - | tested |

Complete: 20. Complete but for the system: 8. Open: 16. Not POSIX utilities and without a sheet: bytesrev, glob, rot13, tr1,
upper.
