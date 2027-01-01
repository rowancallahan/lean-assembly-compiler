# head (XCU head; XCU 1.4; XBD 12)
Theorem: `head_correct`. Page read in full; XCU 1.4 only its general rules.

- DONE `-n N` lines, `-c N` bytes, 10 lines without option; a shorter input is copied whole, no error. `head_correct`
- DONE both `-n` and `-c`: not in the synopsis; refused. `-n 0` (application's fault): nothing.
- DONE stdin without operands; exit 0 / >0. `head_correct`
- OPEN (launcher, SONNET-POSIX) file operands and `-`. `head f` gives 1
- OPEN several files: `==> name <==` before each, with an empty line before all but the first. `head f g`. middle, with the line above
- OPEN 1.4: after a file that cannot be read go on with the others, then >0. `head nofile f`. small, with the lines above
- OPEN (launcher, SONNET-POSIX) 1.4 INPUT FILES: a seekable stdin is left just behind the last byte used. `printf '1\n2\n' >h; (head -n 1; cat) <h` shows only `1`. middle (the launcher must learn how much was used)
- OPEN 1.4 STDERR: a diagnostic for a wrong option or number. `head -q` is silent. small (needs stderr from the tool)
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `head <&-` gives 0
- DONE `--`; signals: default.
- PURPOSE input up to 1 MiB (`yes | head` fails). C locale only.
