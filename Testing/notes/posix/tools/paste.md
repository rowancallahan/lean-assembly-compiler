# paste (XCU paste; XCU 1.4; XBD 12)
Theorem: `paste_correct`. Page read in full.

- DONE any number of files: line k of all, joined by the list in turn; an ended file gives empty lines; nothing when all are empty. `paste_correct`
- DONE `-d list`: used in turn, `\n \t \\ \0` (no character); others are unspecified. `paste_correct`
- DONE `-s`: one line each, the list starts again for each; an empty file gives a newline. `paste_correct`
- DONE several `-` take stdin line by line in turn. `paste_correct`
- DONE without `-s`, a file that cannot be opened: message, no output, >0 (launcher, not proved; the message names no file).
- DONE with `-s`, such a file: message, the others are written, then >0 (launcher, not proved; check.py `paste -s a nofile`).
- DONE 1.4 STDERR: one line for a refusal (launcher; check.py `paste -Z`). It does not say why.
- DONE unreadable stdin as `-`: message, >0 (launcher, not proved).
- PURPOSE input up to 1 MiB; C locale.
