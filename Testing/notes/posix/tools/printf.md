# printf (XCU printf, XBD 5; XCU 1.4)
Theorem: `printf_correct`. XCU page read in full; XBD 5 NOT read (claims on flags and widths are from memory).

## Format
- DONE `\\ \a \b \f \n \r \t \v`, `\ddd` octal, space is literal. `printf_correct`
- DONE `%s %c %d %i %%`; format reused while arguments are left; missing argument is empty or 0.
- OPEN flags `- + space # 0`, field width, precision. `printf '%5s|' a`. middle
- OPEN `%o %u %x %X`. `printf '%x' 255`. small
- OPEN `%b`, with `\0ddd` and `\c` (stops all output). `printf '%b' 'a\nb'`. middle
- OPEN numbered `%n$`. `printf '%1$s' b`. middle
- DONE `a e f g` conversions: not required.

## Arguments
- DONE leading `+` or `-`.
- OPEN C octal and hex constants. `printf '%d' 010` (8), `0x10` (16). small
- OPEN `'c` or `"c` gives the code of c. `printf '%d' "'A"` (65). small
- OPEN signed long range (here < 2^40); overflow is an error that still prints. `printf '%d' 9223372036854775807`. middle
- OPEN bad or partly converted argument: message, print the value so far, go on, exit >0 (now: no output at all). `printf '%d\n' 1x`. middle

## Command line, errors
- DONE 1.4: a first `--` is discarded. `printf_correct`
- OPEN diagnostic on standard error for every error (none now). `printf '%q' a`. small once stdout+stderr exist
- DONE exit 0 / >0; default signals.
- PURPOSE C locale only.
