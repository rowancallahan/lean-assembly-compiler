# cut (XCU cut; XCU 1.4; XBD 12)
Theorem: `cut_correct`. Page read in full; XCU 1.4 only its general rules.

- DONE `-b`, `-c` (bytes and characters are the same here), `-f`. `cut_correct`
- DONE lists: commas or blanks; `N`, `N-M`, `-M`, `N-`; any order, overlaps, repeats; each chosen once, in input order. `cut_correct`
- DONE positions beyond the line are no error. `cut_correct`
- DONE `-d c`, default tab; output fields joined by the same character. `cut_correct`
- DONE a line without delimiter passes unchanged, dropped with `-s`. `cut_correct`
- DONE `-n` accepted; without multi-byte characters it changes nothing. `cut_correct`
- DONE lines of any length; exit 0 / >0. `cut_correct`
- OPEN (launcher, SONNET-POSIX) file operands and `-`. `cut -b 1 f`, `cut -b 1 -` give 1
- OPEN 1.4 STDERR: a diagnostic for a wrong option or list. `cut -b 0` is silent. small (needs stderr from the tool)
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `cut -b 1 <&-` gives 0
- DONE signals: default.
- PURPOSE input up to 1 MiB. C locale only.
