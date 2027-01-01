# uudecode (XCU uudecode and uuencode; XCU 1.4; XBD 12)
Theorem: `uudecode_correct` (only: the output of `uuencode` comes back, without options or with `-o -`, `-o /dev/stdout`). Page read up to APPLICATION USAGE.

- DONE both formats as `uuencode` writes them; lines in front of `begin` are passed over. `uudecode_correct`
- OPEN base64: line ends and other characters outside the table are ignored. `printf 'begin-base64 644 -\nYWJjY\nWJj\n====\n' | uudecode` (writes `abc`, not `abcabc`, status 0); a blank inside a line gives wrong bytes. middle
- DONE `-o outfile` when it is `-` or `/dev/stdout`. `uudecode_correct`
- DONE `--` ends the options. `uudecode_correct`
- DONE file operand (launcher, not proved).
- SYSTEM write the file named in the data or by `-o`, with its mode bits; refuse one without write permission. Now: always stdout, also for another name.
- DONE damaged input without `begin` or end: status >0 (only tested).
- OPEN 1.4 STDERR: a diagnostic for every error. `echo x | uudecode` is silent. small (needs stderr from the tool)
- PURPOSE input up to 1 MiB.
