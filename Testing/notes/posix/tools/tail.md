# tail (XCU tail; XCU 1.4; XBD 12)
Theorem: `tail_correct`. Page read up to APPLICATION USAGE.

- DONE `-n N`, `-c N` from the end (with or without `-`), `+N` from the start, counted from 1; default `-n 10`. `tail_correct`
- DONE the kept end may be at least LINE_MAX*10 bytes: all of the input.
- OPEN `-r`: lines in reverse order, all or the last `-n N`. `tail -r`. middle
- OPEN `-f` with stdin a pipe and no operand is ignored. `printf 'a\n' | tail -f` (1). small (the launcher must say that it is a pipe)
- SYSTEM `-f` on a regular file or FIFO: wait for more.
- OPEN (launcher, SONNET-POSIX) file operand, `-`. `tail file`
- OPEN 1.4 STDERR: a diagnostic for every error. `tail -n x` is silent. small (needs stderr from the tool)
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `tail <&-` (status 0, as for empty input)
- PURPOSE numbers up to 2^40; input up to 1 MiB; C locale.
