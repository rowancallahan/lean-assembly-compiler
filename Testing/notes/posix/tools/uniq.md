# uniq (XCU uniq; XCU 1.4; XBD 12)
Theorem: `uniq_correct`. Page read up to APPLICATION USAGE; XBD 5 (format notation) NOT read.

- DONE equal lines in a row once; `-c -d -u`. `uniq_correct`
- DONE `-f fields`: blanks and then no blanks, fields times; a shorter line compares as empty. `uniq_correct`, fuzz.py
- DONE `-s chars`, after the fields. `uniq_correct`, fuzz.py
- DONE file operands (launcher, not proved; check.py `uniq a`, fuzz_launcher.py).
- SYSTEM `output_file`: writing a file.
- DONE 1.4 STDERR: one line for a refusal (launcher; check.py `uniq -Z`). It does not say why.
- DONE unreadable stdin: message, >0 (launcher; check.py `uniq <&-`).
- PURPOSE `-c` pads the number to 7 places, as the real one. Input up to 1 MiB; C locale.
