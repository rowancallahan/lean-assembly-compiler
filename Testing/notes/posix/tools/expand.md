# expand (XCU expand; XCU 1.4; XBD 12)
Theorem: `expand_correct`. Page read in full; XCU 1.4 only its general rules; XBD 3 (column position) NOT read.

- DONE tabs become spaces up to the next stop, stops every 8 columns; a newline starts at column 0. `expand_correct`
- DONE backspace is copied and takes one column back, not below 0. `expand_correct`
- DONE `-t N` with one positive number. `expand_correct`
- OPEN `-t` with a list of ascending stops, commas or blanks; a tab behind the last stop is one space. `expand -t 4,8`, `expand -t '4 8'` give 1. middle
- OPEN XBD 12: numbers up to 2147483647 are numbers; one we cannot do is refused as out of range. `expand -t 5000` is silent, status 1. small
- DONE file operands (launcher, not proved; check.py `expand a`, fuzz_launcher.py).
- DONE 1.4 STDERR: one line for a refusal (launcher; check.py `expand -Z`). It does not say why.
- DONE unreadable stdin: message, >0 (launcher; check.py `expand <&-`).
- DONE exit 0; `--`; signals: default.
- PURPOSE input up to 1 MiB. C locale only (every other byte is one column).
