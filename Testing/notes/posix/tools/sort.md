# sort (XCU sort; XCU 1.4; XBD 12)
Theorem: `sort_correct`. Page read in full; XBD 7 (collation) NOT read.

- DONE whole lines in byte order; `-r`; `-u`; a last line without newline gets one. `sort_correct`
- OPEN `-c`: only check; 1 if out of order (with `-u`: or a line twice), with a message naming the place. `sort -c` (2). middle (message: stderr from the tool)
- OPEN `-C`: the same without message. `sort -C`. small, with the line above
- OPEN `-m`: merge sorted files. `sort -m`. small (sorting gives the same for sorted input), needs file operands
- OPEN `-n`. `sort -n`. middle
- OPEN `-f`, `-d`, `-i`; equal lines then by all bytes. `sort -f`. middle
- OPEN `-k keydef` (at least nine, with `b d f i n r`). `sort -k 1`. large
- OPEN `-t char`, `-b`. `sort -t :`. middle, with `-k`
- OPEN `-o output`, also an input file. `sort -o o`. SYSTEM part: writing a file; large
- DONE file operands (launcher, not proved; check.py `sort a`, fuzz_launcher.py).
- DONE status 0, errors >1. `sort_correct`
- DONE 1.4 STDERR: one line for a refusal (launcher; check.py `sort -Z`). It does not say why.
- DONE unreadable stdin: message, >0 (launcher; check.py `sort <&-`).
- PURPOSE input up to 1 MiB (`TMPDIR` not used); C locale.
