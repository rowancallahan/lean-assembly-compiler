# printf (XCU printf, XBD 5; XCU 1.4)
Theorem: `printf_correct`. XCU page read in full; XBD 5 NOT read (claims on flags and widths are from memory).

## Format
- DONE `\\ \a \b \f \n \r \t \v`, `\ddd` octal, space is literal. `printf_correct`
- DONE `%s %c %d %i %u %o %x %X %%`; flags `- + space # 0`, width, precision. `printf_correct`
- DONE `%b` with `\0ddd` and `\c`; numbered `%n$`; format reused while arguments are left. `printf_correct`
- DONE `a e f g` conversions: not required.

## Arguments
- DONE sign, C octal and hex constants, `'c`, signed 64-bit range. `printf_correct`
- DONE overflow or partly converted number: value printed, go on, status 1. `printf_correct`

## Command line, errors
- DONE 1.4: a first `--` is discarded. `printf_correct`
- OPEN diagnostic on standard error: the launcher writes one only if nothing was written to stdout. `printf 'a%%q'`. small once stdout+stderr exist
- DONE exit 0 / >0; default signals.
- PURPOSE C locale only.
- PURPOSE width and precision above 1000000 are refused.
