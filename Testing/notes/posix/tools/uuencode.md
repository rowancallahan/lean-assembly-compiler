# uuencode (XCU uuencode; XCU 1.4; XBD 12)
Theorem: `uuencode_correct`. Page read up to APPLICATION USAGE.

- DONE historical format: `begin MODE name`, 45 bytes a line with its length, zero as `` ` ``, the empty line, `end`. `uuencode_correct`
- DONE `-m`: `begin-base64`, the base64 table, `=` padding, lines up to 76, `====`. `uuencode_correct`
- DONE `file` operand before `decode_pathname` (launcher)
- SYSTEM the mode bits of the input file (always 644 here).
- DONE 1.4 STDERR: one line for every failure, by the launcher (not proved; `fuzz.py` asserts it)
- DONE unreadable stdin: message, >0 (launcher)
- PURPOSE input up to 1 MiB.
