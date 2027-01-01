# diff (XCU diff; XCU 1.4; XBD 12)
Theorem: `diff_correct`. Page read in full.

- DONE normal output; `-u`, `-U n`; `\ No newline` lines; status 0 / 1 / >1. `diff_correct`
- DONE list is shortest up to 2000 changed lines, above that only correct ("should be minimal").
- DONE `-` for standard input (launcher; tested by hand). Binary files as text: implementation-defined.
- OPEN `-b`. `diff -b f1 f2`. middle
- DONE `-e` and `-f` (the same bytes as GNU when the matching is the same). A missing newline at the end of a file is added, status 1 (GNU: status 2; POSIX does not define such input). `diff_correct`
- OPEN `-c`, `-C n` format. `diff -c f1 f2`. middle, plus the line below
- SYSTEM file times in the headers of `-c`, `-C`, `-u`, `-U` (ours: none); TZ.
- SYSTEM directories: `-r`, `Only in`, file against directory. `diff -r d1 d2`
- DONE a line on standard error for an error (launcher).
- DONE the message names the file that cannot be read (launcher).
- PURPOSE two inputs up to 1 MiB together; C locale.
