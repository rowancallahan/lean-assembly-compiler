# od (XCU od; XCU 1.4; XBD 12)
Theorem: `od_correct`. Page read in full except the table of names for `-t a`.

- DONE `-A d|o|x|n`; final offset line. `od_correct`
- DONE `-t o1 o2 u1 u2 x1 x2 c`, `-b`, `-c` with `\0 \a \b \t \n \v \f \r`, 3-digit octal else.
- DONE default `-t o2`; `-v`; `*` for repeated lines; short last unit filled with zero bytes.
- OPEN `-j skip` (0x, 0, b k m; too short input is an error). `od -j 1`. small
- OPEN `-N count`. `od -N 1`. small
- OPEN several types in one `-t` and several `-t`/`-b`/`-c`, one line each in the order given; `-t x2 -t c` now shows only the last, status 0. `od -t x1c`, `od -b -c`. middle
- OPEN sizes 4 and 8, `C S I L`, no size means int. `od -t x4`, `od -t x`. middle
- OPEN signed `-t d1 d2 d4 d8`. `od -t d1`. small
- OPEN `-t a` named characters. `od -t a`. small
- OPEN `-t f` (4, 8, long double). `od -t fF`. large (exact decimal printing of floats)
- OPEN XSI `-d -o -s -x`. `od -x`. small
- OPEN XSI offset operand `[+]offset[.][b]`. `od f +8`. small
- OPEN (launcher, SONNET-POSIX) file operands, `-`. `od file`
- OPEN 1.4 STDERR: a diagnostic for every error. `od -t q` is silent. small
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `od <&-`
- PURPOSE input up to 1 MiB. C locale only.
