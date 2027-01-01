# tail (XCU tail; XCU 1.4; XBD 12)
Theorem: `tail_correct`. Page read up to APPLICATION USAGE.

- DONE `-n N`, `-c N` from the end (with or without `-`), `+N` from the start, counted from 1; default `-n 10`. `tail_correct`
- DONE the kept end may be at least LINE_MAX*10 bytes: all of the input.
- DONE `-r`: lines in reverse order, all or the last `-n N`. `tail_correct`, fuzz.py against `tac`
- DONE `-f` with stdin a pipe and no operand is ignored (`tail_correct`; check.py `tail -f` on a pipe).
- SYSTEM `-f` on a regular file or FIFO: wait for more.
- DONE file operand, `-` (launcher; check.py `tail -n 1 a`).
- DONE 1.4 STDERR: one line for every error (launcher). It does not say which.
- DONE unreadable stdin: message, >0 (launcher; check.py `tail <&-`).
- PURPOSE numbers up to 2^40; input up to 1 MiB; C locale.
