# tee (XCU tee; XCU 1.4; XBD 12)
Theorem: `tee_correct`. Page read up to APPLICATION USAGE.

- DONE stdin copied to stdout; `-a -i` accepted, `--`. `tee_correct`
- SYSTEM file operands (at least 13, `-` is a file of that name), written or with `-a` appended. Now: the copy to stdout, status 1.
- SYSTEM a failed write to one file: the others go on, status >0.
- OPEN (launcher, SONNET-POSIX) `-i` ignores SIGINT. `tee -i`, then SIGINT while it waits for input: it is killed. small
- SYSTEM output is not buffered: bytes go on as they arrive.
- DONE 1.4 STDERR: one line for a refusal (launcher; check.py `tee -Z`). It does not say why.
- DONE unreadable stdin: message, >0 (launcher; check.py `tee <&-`).
- DONE a failed write to stdout: message, >0 (launcher, not proved).
- PURPOSE input up to 1 MiB.
