# uuencode (XCU uuencode; XCU 1.4; XBD 12)
Theorem: `uuencode_correct`. Page read up to APPLICATION USAGE.

- DONE historical format: `begin MODE name`, 45 bytes a line with its length, zero as `` ` ``, the empty line, `end`. `uuencode_correct`
- DONE `-m`: `begin-base64`, the base64 table, `=` padding, lines up to 76, `====`. `uuencode_correct`
- OPEN (launcher, SONNET-POSIX) `file` operand before `decode_pathname`. `uuencode file name` (1)
- SYSTEM the mode bits of the input file (always 644 here).
- OPEN 1.4 STDERR: a diagnostic for every error. `uuencode` is silent. small (needs stderr from the tool)
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `uuencode x <&-` (status 0, as for empty input)
- PURPOSE input up to 1 MiB.
