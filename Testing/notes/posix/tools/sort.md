# sort (XCU sort; XCU 1.4; XBD 12)
Theorem: `sort_correct` (stdout and stderr). Page read in full; XBD 7 (collation) NOT read.

- DONE whole lines in byte order; `-r`; `-u`; a last line without newline gets one. `sort_correct`
- DONE `-c`: only check; 1 if out of order (with `-u`: or a line twice), with a line on stderr that names the place. `sort_correct`
- DONE `-C`: the same without message. `sort_correct`
- DONE `-m`: taken; sorting gives what merging gives for sorted input. `sort_correct`
- DONE `-n`: the number in front, with sign and point; equal numbers then by all bytes. `sort_correct`, sortmodel.py
- DONE `-f`, `-d`, `-i`, `-b` for whole lines; equal lines then by all bytes. `sort_correct`, sortmodel.py
- DONE `-k` KEYDEF, any number, with the letters b d f i n r at either end; a number above 2^40 counts as 2^40. `sort_correct`, sortmodel.py
- DONE `-t` CHAR: one byte between two fields; without it a field begins with its blanks. `sort_correct`
- OPEN `-o output`, also an input file. `sort -o o`. SYSTEM part: writing a file; large
- DONE file operands (launcher, not proved; check.py `sort a`, fuzz_launcher.py).
- DONE status 0, 1 for disorder, errors >1. `sort_correct`
- DONE 1.4 STDERR: one line for a refusal (launcher; check.py `sort -Z`). It does not say why.
- DONE unreadable stdin: message, >0 (launcher; check.py `sort <&-`).
- PURPOSE input up to 1 MiB (`TMPDIR` not used); C locale.
