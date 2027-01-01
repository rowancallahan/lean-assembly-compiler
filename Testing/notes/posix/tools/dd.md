# dd (XCU dd; XCU 1.4)
Theorem: `dd_correct`. Page read up to RATIONALE; the XSI EBCDIC tables read as GNU dd's numbers.

- DONE `ibs= obs= bs= cbs= skip= seek= count=`; sizes as numbers with `k` or `b`, and products with `x`. `dd_correct`
- DONE `conv=` a list of `lcase ucase swab sync block unblock noerror notrunc`; `iflags=fullblock`; a first `--`. `dd_correct`
- DONE operands before input; a diagnostic for an error and unreadable stdin (launcher, not proved).
- DONE `records in`, `records out`, `truncated records` on standard error at the end. `dd_correct`
- DONE XSI `conv=ascii ebcdic ibm` (with `cbs=`, refused without). The tables are pictures in the text; the numbers are the ones of GNU dd, compared with the pictures by the coordinator. `dd_correct`, `from_to`
- DONE `if=file` (launcher, not proved; check.py `dd if=a`).
- SYSTEM `of=`, `conv=notrunc`, `conv=noerror` (write a file, input errors), SIGINT report.
- PURPOSE block sizes, seek and cbs at most 16 MiB. Input up to 1 MiB. C locale only.
