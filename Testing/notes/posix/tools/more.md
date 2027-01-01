# more (XCU more; XCU 1.4; XBD 12)
Theorem: `more_correct`. Page read up to the first terminal commands, plus EXIT STATUS and CONSEQUENCES OF ERRORS; the other terminal commands and the informative sections NOT read.

- DONE stdin without operands, and for `-`. `more_correct`
- DONE not to a terminal the files are copied without change; no headings (GNU and toybox write one for every file). `more_correct`
- DONE `-s`: several empty lines as one, also not to a terminal. `more_correct`
- DONE `-c -e -i -u`, `-n N`, `-p command`, `-t tag` accepted; no effect when not to a terminal. `more_correct`
- DONE `--` ends the options. `more_correct`
- OPEN `MORE` variable: its `-s` counts. `MORE=-s more a`. small, needs the line for `-s` and the environment in the tool (launcher)
- DONE `-` is stdin at that place. `more_correct` (with its heading, see above)
- DONE a file that cannot be read: message, go on, >0 (launcher)
- OPEN (launcher, SONNET-POSIX) more than 255 file operands (our limit). `more $(yes a | head -n 256)`
- DONE unreadable stdin: message, >0 (launcher, not proved).
- SYSTEM to a terminal: screens, prompt, commands, search, folding, backspace underlining, `LINES COLUMNS TERM EDITOR`, SIGWINCH and SIGCONT.
- PURPOSE input up to 1 MiB; C locale.
