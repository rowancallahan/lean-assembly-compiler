# asa (XCU asa; XCU 1.4; XBD 12)
Theorem: `asa_correct`. Page read in full; XCU 1.4 only its general rules.

- DONE first character of each line removed; space: the rest unchanged; `0`: an empty line first; `1`: form feed first; `+`: the newline before becomes a carriage return. `asa_correct`
- DONE `+` on the very first line counts as a space. `asa_correct`
- DONE other first characters and empty lines (unspecified): as a space.
- DONE standard input when there are no operands; exit 0. `asa_correct`
- OPEN (launcher, SONNET-POSIX) file operands, in order, and `-`. `asa f`
- OPEN 1.4: a first `--` is discarded. `asa --` gives 1. small
- OPEN 1.4 STDERR: a diagnostic for a wrong argument or option. `asa -x` is silent. small (needs stderr from the tool)
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `asa <&-` gives 0
- DONE signals: default.
- PURPOSE input up to 1 MiB. C locale only.
