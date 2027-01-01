# expand (XCU expand; XCU 1.4; XBD 12)
Theorem: `expand_correct`. Page read in full; XCU 1.4 only its general rules; XBD 3 (column position) NOT read.

- DONE tabs become spaces up to the next stop, stops every 8 columns; a newline starts at column 0. `expand_correct`
- DONE backspace is copied and takes one column back, not below 0. `expand_correct`
- DONE `-t N` with one positive number. `expand_correct`
- DONE `-t` with a list of ascending stops, commas or blanks; a tab behind the last stop is one space. `expand_correct`, fuzz.py
- DONE XBD 12: a number we cannot do (above 4096) is refused with one line (launcher; check.py `expand -t 5000`). PURPOSE limit.
- DONE file operands (launcher, not proved; check.py `expand a`, fuzz_launcher.py).
- DONE 1.4 STDERR: one line for a refusal (launcher; check.py `expand -Z`). It does not say why.
- DONE unreadable stdin: message, >0 (launcher; check.py `expand <&-`).
- DONE exit 0; `--`; signals: default.
- PURPOSE input up to 1 MiB. C locale only (every other byte is one column).
