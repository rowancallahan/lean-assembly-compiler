# cksum (XCU cksum; XCU 1.4; XBD 12)
Theorem: `cksum_correct`. Page read in full except the table and programs in RATIONALE; XCU 1.4 only its general rules.

- DONE CRC of the bytes followed by the length (low byte first, as few bytes as needed), complemented. `cksum_correct`
- DONE without operands: stdin, output `CRC LENGTH` and newline, no name; exit 0. `cksum_correct`
- DONE file operands: a line for each with its name as given; `-` is stdin. `cksum_correct`, check.py `cksum a b`
- DONE 1.4: after a file that cannot be read the others go on, then 1 (launcher; check.py `cksum a nofile b`).
- DONE 1.4: a first `--` is discarded. `cksum_correct`
- DONE 1.4 STDERR: one line for a wrong option (launcher; check.py `cksum -Z`). It does not say which.
- DONE unreadable stdin: message, >0 (launcher; check.py `cksum <&-`).
- DONE signals: default.
- PURPOSE input up to 1 MiB. C locale only.
