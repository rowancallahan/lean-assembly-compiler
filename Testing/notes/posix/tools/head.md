# head (XCU head; XCU 1.4; XBD 12)
Theorem: `head_correct`. Page read in full; XCU 1.4 only its general rules.

- DONE `-n N` lines, `-c N` bytes, 10 lines without option; a shorter input is copied whole, no error. `head_correct`
- DONE both `-n` and `-c`: not in the synopsis; refused. `-n 0` (application's fault): nothing.
- DONE stdin without operands; exit 0 / >0. `head_correct`
- DONE file operands and `-`. `head_correct`, check.py `head a b -n 1`
- DONE several files: `==> name <==` before each, with an empty line before all but the first. `head_correct`
- DONE 1.4: after a file that cannot be read the others go on, then 1 (launcher; check.py `head nofile`).
- SYSTEM (seeking on standard input) 1.4 INPUT FILES: a seekable stdin is left just behind the last byte used. `printf '1\n2\n' >h; (head -n 1; cat) <h` shows only `1`. middle (the launcher must learn how much was used)
- DONE 1.4 STDERR: one line for a wrong option or number (launcher). It does not say which.
- DONE unreadable stdin: message, >0 (launcher; check.py `head <&-`).
- DONE `--`; signals: default.
- PURPOSE input up to 1 MiB (`yes | head` fails). C locale only.
