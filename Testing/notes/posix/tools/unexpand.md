# unexpand (XCU unexpand; XCU 1.4; XBD 12)
Theorem: `unexpand_correct`. Page read up to APPLICATION USAGE.

- DONE blanks at the start of a line to tabs and then spaces, same columns; stops every 8. `unexpand_correct`
- DONE `-a`: also inside lines; one space alone stays. `-t N`: as `-a`. A backspace is copied and moves one column back, not before the first. `unexpand_correct`
- OPEN `-t` with a list of stops (blanks or commas, ascending); nothing is changed after the last one. `unexpand -t 2,4`. middle
- OPEN (launcher, SONNET-POSIX) file operands. `unexpand file`
- OPEN 1.4 STDERR: a diagnostic for every error. `unexpand -t 0` is silent. small (needs stderr from the tool)
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `unexpand <&-` (status 0, as for empty input)
- PURPOSE N up to 4096; input up to 1 MiB; C locale.
