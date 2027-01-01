# cut (XCU cut; XCU 1.4; XBD 12)
Theorem: `cut_correct`. Page read in full; XCU 1.4 only its general rules.

- DONE `-b`, `-c` (bytes and characters are the same here), `-f`. `cut_correct`
- DONE lists: commas or blanks; `N`, `N-M`, `-M`, `N-`; any order, overlaps, repeats; each chosen once, in input order. `cut_correct`
- DONE positions beyond the line are no error. `cut_correct`
- DONE `-d c`, default tab; output fields joined by the same character. `cut_correct`
- DONE a line without delimiter passes unchanged, dropped with `-s`. `cut_correct`
- DONE `-n` accepted; without multi-byte characters it changes nothing. `cut_correct`
- DONE lines of any length; exit 0 / >0. `cut_correct`
- DONE file operands (launcher, not proved; check.py `cut a`, fuzz_launcher.py).
- DONE 1.4 STDERR: one line for a refusal (launcher; check.py `cut -Z`). It does not say why.
- DONE unreadable stdin: message, >0 (launcher; check.py `cut <&-`).
- DONE signals: default.
- PURPOSE input up to 1 MiB. C locale only.
