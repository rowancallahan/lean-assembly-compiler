# uniq (XCU uniq; XCU 1.4; XBD 12)
Theorem: `uniq_correct`. Page read up to APPLICATION USAGE; XBD 5 (format notation) NOT read.

- DONE equal lines in a row once; `-c -d -u`. `uniq_correct`
- OPEN `-f fields`. `uniq -f 1`. small
- OPEN `-s chars`, after the fields. `uniq -s 1`. small
- OPEN (launcher, SONNET-POSIX) `input_file`, `-`. `uniq file`, `uniq -`
- SYSTEM `output_file`: writing a file.
- OPEN 1.4 STDERR: a diagnostic for every error. `uniq -f 1` is silent. small (needs stderr from the tool)
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `uniq <&-` (status 0, as for empty input)
- PURPOSE `-c` pads the number to 7 places, as the real one. Input up to 1 MiB; C locale.
