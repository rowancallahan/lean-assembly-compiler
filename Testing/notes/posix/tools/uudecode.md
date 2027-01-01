# uudecode (XCU uudecode and uuencode; XCU 1.4; XBD 12)
Theorem: `uudecode_correct` (the output of `uuencode` comes back, without options or with `-o -`, `-o /dev/stdout`) and `uudecode_base64` (what is written for any base64 lines). Page read up to APPLICATION USAGE.

- DONE both formats as `uuencode` writes them; lines in front of `begin` are passed over. `uudecode_correct`
- DONE base64: line ends and other characters outside the table are ignored, `=` ends a group, the line `====` ends the data; without it nothing, status 1. `uudecode_base64` (any lines behind `begin-base64`). GNU (sharutils) refuses blanks and empty lines
- DONE `-o outfile` when it is `-` or `/dev/stdout`. `uudecode_correct`
- DONE `--` ends the options. `uudecode_correct`
- DONE file operand (launcher, not proved).
- SYSTEM write the file named in the data or by `-o`, with its mode bits; refuse one without write permission. Now: always stdout, also for another name.
- DONE damaged input without `begin` or end: status >0 (only tested).
- DONE 1.4 STDERR: one line for every failure, by the launcher (not proved; `fuzz.py` asserts it)
- PURPOSE input up to 1 MiB.
