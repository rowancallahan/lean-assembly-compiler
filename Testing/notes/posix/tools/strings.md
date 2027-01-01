# strings (XCU strings; XCU 1.4; XBD 12)
Theorem: `strings_correct`. Page read in full; XBD 7 (class `print`) NOT read.

- DONE runs of 4 or more printable characters, one per line. A tab counts as one and a run may end at any byte or at the end: POSIX lets more strings be written. `strings_correct`
- DONE `-a`: the whole input (we always read all). `-n number`. `strings_correct`
- OPEN `-t d|o|x`: the byte offset in front. `strings -t d`. small
- OPEN (launcher, SONNET-POSIX) file operands. `strings file` (`-` is unspecified)
- OPEN 1.4 STDERR: a diagnostic for every error. `strings -n 0` is silent. small (needs stderr from the tool)
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `strings <&-` (status 0, as for empty input)
- PURPOSE `-n` up to 2^40; input up to 1 MiB; C locale.
