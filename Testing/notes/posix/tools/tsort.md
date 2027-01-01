# tsort (XCU tsort; XCU 1.4; XBD 12)
Theorem: `tsort_correct`. Page read up to APPLICATION USAGE.

- DONE pairs of words separated by blanks and newlines; each item once, one per line, in an order that keeps all pairs; a pair of equal words only says that it is there. `tsort_correct`
- DONE an odd number of words or a loop: status >0. `tsort_correct`
- OPEN a loop: messages on stderr that say so and name its items. `echo a b b a | tsort` (silent, status 1). middle
- OPEN `-w`: status is the number of loops. `tsort -w`. middle, with the line above
- OPEN `--` ends the options. `echo a b | tsort --` (1). small
- OPEN (launcher, SONNET-POSIX) file operand, `-`. `tsort file`
- OPEN 1.4 STDERR: a diagnostic for every error. `echo a | tsort` is silent. small (needs stderr from the tool)
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `tsort <&-` (status 0, as for empty input)
- PURPOSE input up to 1 MiB, time grows with the square of the number of words; C locale.
