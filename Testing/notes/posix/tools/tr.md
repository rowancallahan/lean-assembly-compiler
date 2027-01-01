# tr (XCU tr; XCU 1.4; XBD 12)
Theorem: `tr_correct`. Page read in full up to APPLICATION USAGE.

- DONE four forms; `-c -C -d -s`, grouped options, `--`. `tr_correct` (`-C` = `-c` in the C locale)
- DONE characters, `\ddd`, `\\ \a \b \f \n \r \t \v`, ranges (octal ends too). A reversed range is refused: allowed.
- DONE the 12 classes in string1; `[:lower:]`/`[:upper:]` case conversion; classes in string2 with -ds.
- DONE `-d` with `-s`; `-s` uses the last operand's set, after translation or deletion.
- DONE string2 shorter than string1: unspecified (pads with the last, as BSD).
- DONE any bytes on stdin.
- DONE `[=c=]` (in the C locale the class of c is c). `tr_correct`
- DONE `[c*n]` (octal behind 0), `[c*]` and `[c*0]` in string2 when translating. `tr_correct`
- PURPOSE `[c*n]` with n above 65536 is refused; in string1 every repeat is refused.
- DONE a diagnostic for an error (one line, by the launcher, not proved).
- DONE unreadable stdin: message, status >0. launcher, `fuzz_launcher.py`
- PURPOSE input up to 1 MiB (no streaming yet). C locale only.
- OPEN an unknown class name is taken as characters, status 0. `printf a | tr '[:nope:]' b`. small (found by check.py)
