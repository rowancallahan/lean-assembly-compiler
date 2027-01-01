# unexpand (XCU unexpand; XCU 1.4; XBD 12)
Theorem: `unexpand_correct`. Page read up to APPLICATION USAGE.

- DONE blanks at the start of a line to tabs and then spaces, same columns; stops every 8. `unexpand_correct`
- DONE `-a`: also inside lines; one space alone stays. `-t N`: as `-a`. A backspace is copied and moves one column back, not before the first. `unexpand_correct`
- DONE `-t` with a list of stops (blanks or commas, ascending); nothing is changed after the last one. `unexpand_correct`, fuzz.py (GNU loses its place after a backspace).
- DONE file operands (launcher, not proved; check.py `unexpand a`, fuzz_launcher.py).
- DONE 1.4 STDERR: one line for a refusal (launcher; check.py `unexpand -Z`). It does not say why.
- DONE unreadable stdin: message, >0 (launcher; check.py `unexpand <&-`).
- PURPOSE N up to 65536; input up to 1 MiB; C locale.
