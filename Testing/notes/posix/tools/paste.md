# paste (XCU paste; XCU 1.4; XBD 12)
Theorem: `paste_correct`. Page read in full.

- DONE two files: line k of both joined by a tab, a newline at the end; the shorter one gives empty lines. `paste_correct`
- DONE `-d list`: used in turn, `\n \t \\ \0` (no character); others are unspecified. `paste_correct`
- DONE `-s` for two files: one line each, the list starts again for each; an empty file gives a newline. `paste_correct`
- OPEN one file, and three or more (at least 12), the list in turn across them. `paste a` (2), `paste a b c` (1). middle (theorem and launcher's `files: 2`)
- OPEN several `-` read stdin line by line in turn. `printf '1\n2\n' | paste - -` (`1<tab>2`; we write two lines, status 0). middle, with the line above
- DONE without `-s`, a file that cannot be opened: message, no output, >0 (launcher, not proved; the message names no file).
- OPEN (launcher, SONNET-POSIX) with `-s`, such a file: message, go on with the others, then >0. `paste -s nofile a`
- OPEN 1.4 STDERR: a diagnostic for every error. `paste a b c` is silent. small (needs stderr from the tool)
- DONE unreadable stdin as `-`: message, >0 (launcher, not proved).
- PURPOSE input up to 1 MiB; C locale.
