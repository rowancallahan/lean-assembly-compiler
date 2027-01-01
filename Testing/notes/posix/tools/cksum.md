# cksum (XCU cksum; XCU 1.4; XBD 12)
Theorem: `cksum_correct`. Page read in full except the table and programs in RATIONALE; XCU 1.4 only its general rules.

- DONE CRC of the bytes followed by the length (low byte first, as few bytes as needed), complemented. `cksum_correct`
- DONE without operands: stdin, output `CRC LENGTH` and newline, no name; exit 0. `cksum_correct`
- OPEN (launcher, SONNET-POSIX) file operands: a line for each with its name, `-` if taken as stdin. `cksum f` gives 1. middle (tool needs the names too)
- OPEN 1.4: after a file that cannot be read go on with the others, then >0. `cksum nofile f`. small, with the line above
- OPEN 1.4: a first `--` is discarded. `cksum --` gives 1. small
- OPEN 1.4 STDERR: a diagnostic for a wrong argument or option. `cksum -x` is silent. small (needs stderr from the tool)
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `cksum <&-` prints `4294967295 0`, status 0
- DONE signals: default.
- PURPOSE input up to 1 MiB. C locale only.
