# expand (XCU expand; XCU 1.4; XBD 12)
Theorem: `expand_correct`. Page read in full; XCU 1.4 only its general rules; XBD 3 (column position) NOT read.

- DONE tabs become spaces up to the next stop, stops every 8 columns; a newline starts at column 0. `expand_correct`
- DONE backspace is copied and takes one column back, not below 0. `expand_correct`
- DONE `-t N` with one positive number. `expand_correct`
- OPEN `-t` with a list of ascending stops, commas or blanks; a tab behind the last stop is one space. `expand -t 4,8`, `expand -t '4 8'` give 1. middle
- OPEN XBD 12: numbers up to 2147483647 are numbers; one we cannot do is refused as out of range. `expand -t 5000` is silent, status 1. small
- OPEN (launcher, SONNET-POSIX) file operands; a file that cannot be read: message and stop, >0. `expand f` gives 1
- OPEN 1.4 STDERR: a diagnostic for a wrong option or list. `expand -q` is silent. small (needs stderr from the tool)
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `expand <&-` gives 0
- DONE exit 0; `--`; signals: default.
- PURPOSE input up to 1 MiB. C locale only (every other byte is one column).
