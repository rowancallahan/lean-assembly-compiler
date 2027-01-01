# more (XCU more; XCU 1.4; XBD 12)
Theorem: `more_correct`. Page read up to the first terminal commands, plus EXIT STATUS and CONSEQUENCES OF ERRORS; the other terminal commands and the informative sections NOT read.

- DONE not to a terminal: the bytes of the files in order; stdin without operands. `more_correct`
- OPEN not to a terminal the files are copied without change: we (as the Linux one) add a heading of colons and the name for every file operand, and `more_correct` says so. `more a`. small
- OPEN `-s`: several empty lines as one, also not to a terminal. `more -s a` (taken as a file name, "cannot read", 2). small
- OPEN `-c -e -i -u`, `-n N`, `-p command`, `-t tag` accepted (without effect when not to a terminal; `-t` needs tags, optional). `more -e a`. small
- OPEN `--` ends the options. `more -- a`. small, with the line above
- OPEN `MORE` variable: its `-s` counts. `MORE=-s more a`. small, needs the line for `-s` and the environment in the tool (launcher)
- DONE `-` is stdin at that place. `more_correct` (with its heading, see above)
- OPEN (launcher, SONNET-POSIX) a file that cannot be read: message with its name, go on with the others, then >0. `more a nofile` (nothing written)
- OPEN (launcher, SONNET-POSIX) more than 255 file operands (our limit). `more $(yes a | head -n 256)`
- DONE unreadable stdin: message, >0 (launcher, not proved).
- SYSTEM to a terminal: screens, prompt, commands, search, folding, backspace underlining, `LINES COLUMNS TERM EDITOR`, SIGWINCH and SIGCONT.
- PURPOSE input up to 1 MiB; C locale.
