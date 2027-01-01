# tsort (XCU tsort; XCU 1.4; XBD 12)
Theorem: `tsort_correct`. Page read up to APPLICATION USAGE.

- DONE pairs of words separated by blanks and newlines; each item once, one per line, in an order that keeps all pairs; a pair of equal words only says that it is there. `tsort_correct`
- DONE an odd number of words: no output, status 1. `tsort_correct`
- DONE a loop: every item is still written once; stderr names the items of each loop found (`tsort: cycle: a b`), only pairs into the first of these may be broken; status 1. `tsort_correct`
- DONE `-w`: status is the number of loops broken, at most 124. Which loops are found, and so their number, is this program's choice. `tsort_correct`
- DONE `--` ends the options (launcher; check.py `tsort -- a`).
- DONE file operand (launcher, not proved; check.py `tsort a`).
- DONE 1.4 STDERR: one line for a refusal (launcher; check.py `tsort -Z`). It does not say why.
- DONE unreadable stdin: message, >0 (launcher; check.py `tsort <&-`).
- PURPOSE input up to 1 MiB, time grows with the square of the number of words; C locale.
