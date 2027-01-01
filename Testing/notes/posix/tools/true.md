# true (XCU true; XCU 1.4)
Theorem: `true_correct`. Page read up to APPLICATION USAGE.

- DONE status 0, nothing written, stdin not read; arguments, also `--`, change nothing. `true_correct`
- OPEN (launcher, SONNET-POSIX) status 0 also with stdout closed. `true >&-` ("write failed", 2). small
- OPEN (launcher, SONNET-POSIX) status 0 with any number of arguments. `true $(seq 256)` (2). small
