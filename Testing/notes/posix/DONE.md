# Where each tool stands against POSIX.1-2024

From the sheets in `tools/`. "Complete" means the sheet has no line left open; it is not a proof of conformance. Each sheet
says which pages were read. All tools: C locale only, input held in memory (up to 1 MiB), one diagnostic line or none where
the sheet says so. The theorem of a tool says what the sheet marks with its name; the launcher (C) is not proved.

## Complete (20)
basename, cksum, cmp, comm, cut, dirname, echo, expand, false, fold, join, nl, paste, printf, strings, tr, true, tsort,
unexpand, wc

## Complete but for what waits for the system (8)
| tool | but for |
|---|---|
| cal | no operand: the current month (clock, time zone) |
| cat | `-u`: bytes written as they arrive |
| head | a seekable stdin left behind the last byte used |
| pathchk | checks against the file system (without `-p`, and `-P` alone) |
| sort | `-o` (writing a file) |
| tail | `-f` on a file or FIFO that grows |
| tee | writing the files; output as it arrives |
| uniq | `output_file` operand |

## Open (16); those lines that wait for the system are not repeated
| tool | open |
|---|---|
| asa | file operands, `--`, diagnostics, unreadable stdin |
| awk | own functions, `-f`, assignment operands, `ARGC`/`ARGV`, `getline`, `nextfile`, `RS`, more of `printf`, `fflush`, `ENVIRON` |
| dd | `conv=ascii ebcdic ibm`, `if=file` |
| diff | `-b`, `-c`/`-C` |
| expr | the `:` operator |
| gettext | `-d`, `-e`, `-E`, `-s`, `-n`, `--`, diagnostics |
| grep | back-references, `-f`, `-s`; `*?` and the like are refused |
| iconv | `-c`, `-s`, `-l`, default codeset, file operands, diagnostics, unreadable stdin |
| more | not to a terminal: heading added, `-s` and other options, `MORE`, `--`, unreadable files, over 255 files |
| ngettext | `-e`, `-E`, `-d`, `--`, how `n` is read, diagnostics |
| od | `-t f`, the `+offset` operand |
| patch | fuzzy placing, `-c`, `-e`, `-R`, `-N`, `-l`, `-D`, `-i`, several patches, indented patches, diagnostics |
| sed | `n N D`, `: b t`, `y`, `l`, `i` flag, empty expression, back-references, `-f`, text over two `-e`, some delimiters, unreadable files |
| test | `<` `>`, the name `[`, diagnostics |
| uudecode | base64 with stray characters, file operand, `-o /dev/stdout`, `--`, diagnostics |
| uuencode | file operand, diagnostics, unreadable stdin |

Not POSIX utilities and without a sheet: bytesrev, glob, rot13, tr1, upper.
