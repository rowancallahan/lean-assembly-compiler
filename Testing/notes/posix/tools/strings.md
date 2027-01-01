# strings (XCU strings; XCU 1.4; XBD 12)
Theorem: `strings_correct`. Page read in full; XBD 7 (class `print`) NOT read.

- DONE runs of 4 or more printable characters, one per line. A tab counts as one and a run may end at any byte or at the end: POSIX lets more strings be written. `strings_correct`
- DONE `-a`: the whole input (we always read all). `-n number`. `strings_correct`
- DONE `-t d|o|x`: the byte offset from the start of the file in front, `"%d %s"` as the standard has it (GNU pads). `strings_correct`, fuzz.py
- DONE file operands (launcher, not proved; check.py `strings a`, fuzz_launcher.py).
- DONE 1.4 STDERR: one line for a refusal (launcher; check.py `strings -Z`). It does not say why.
- DONE unreadable stdin: message, >0 (launcher; check.py `strings <&-`).
- PURPOSE `-n` up to 2^40; input up to 1 MiB; C locale.
