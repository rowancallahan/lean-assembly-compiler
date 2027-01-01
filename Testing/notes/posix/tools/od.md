# od (XCU od; XCU 1.4; XBD 12)
Theorem: `od_correct`. Page read in full except the table of names for `-t a`.

- DONE `-A d|o|x|n`; final offset line. `od_correct`
- DONE `-t` with `a c`, `d o u x` of 1 2 4 8 bytes or `C S I L` (none: 4), several types and several `-t`/`-bcdosx` in their order. `od_correct`
- DONE default `-t o2`; `-v`; `*` for repeated blocks; short last unit filled with zero bytes. `od_correct`
- DONE `-j skip` (0x, 0, b k m; too short input: status 1) and `-N count`. `od_correct`
- DONE any bytes on stdin; diagnostic for an error and unreadable stdin (launcher, not proved).
- OPEN `-t f` (4, 8, long double). `od -t fF`. large (exact decimal printing of floats)
- OPEN XSI offset operand `[+]offset[.][b]`. `od f +8`. small (launcher)
- OPEN (launcher, SONNET-POSIX) getopt of the file operands needs `j:N:dosx`. `od -j 1 file`. small
- PURPOSE input up to 1 MiB. C locale only.
