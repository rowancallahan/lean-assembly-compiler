# dd (XCU dd; XCU 1.4)
Theorem: `dd_correct`. Page read up to RATIONALE; the XSI EBCDIC tables NOT read.

- DONE `bs= skip= count=` (plain numbers), `conv=lcase`, `conv=ucase`; operands before input. `dd_correct`
- OPEN STDERR `%u+%u records in` / `records out` on completion (required). `dd </dev/null`. middle
- OPEN `ibs= obs=` and their output blocking; `bs=` with other conversions. `dd ibs=1`. middle
- OPEN sizes with `k`, `b`, and products `x`. `dd bs=2x2`. small
- OPEN sizes and counts beyond 1048576. `dd bs=2097152`. small
- OPEN several conversions `conv=a,b`. `dd conv=sync,ucase`. small
- OPEN `conv=swab`, `conv=sync`. small each
- OPEN `conv=block unblock` with `cbs=`, and the `truncated records` line. middle
- OPEN XSI `conv=ascii ebcdic ibm`. middle (tables)
- OPEN `iflags=fullblock` accepted (no short reads here). small
- OPEN `seek=` on standard output (zero bytes first). small
- OPEN 1.4: a first `--` is discarded. `dd -- bs=2`. small
- OPEN (launcher, SONNET-POSIX) `if=file`. `dd if=f`
- OPEN diagnostic on standard error for every error. `dd x=1` is silent. small
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `dd <&-`
- SYSTEM `of=`, `conv=notrunc`, `conv=noerror` (write a file, input errors), SIGINT report.
- PURPOSE input up to 1 MiB. C locale only.
