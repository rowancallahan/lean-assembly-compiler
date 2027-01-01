# tr (XCU tr; XCU 1.4; XBD 12)
Theorem: `tr_correct`. Page read in full up to APPLICATION USAGE.

- DONE four forms; `-c -C -d -s`, grouped options, `--`. `tr_correct` (`-C` = `-c` in the C locale)
- DONE characters, `\ddd`, `\\ \a \b \f \n \r \t \v`, ranges (octal ends too). A reversed range is refused: allowed.
- DONE the 12 classes in string1; `[:lower:]`/`[:upper:]` case conversion; classes in string2 with -ds.
- DONE `-d` with `-s`; `-s` uses the last operand's set, after translation or deletion.
- DONE string2 shorter than string1: unspecified (pads with the last, as BSD).
- DONE any bytes on stdin.
- OPEN `[=c=]` equivalence class. `echo abc | tr '[=a=]' x` must give xbc: run it, ours gives `xbc` only by accident (reads `[ = a ]` as characters). `echo 'a=' | tr '[=a=]' x` gives `xx`, must be `x=`. small
- OPEN `[x*n]` and `[x*]` in string2 (n with leading 0 is octal). `echo ab | tr ab '[c*]'` (cc). middle
- OPEN 1.4 STDERR: a diagnostic for every error. `tr z-a x` is silent. small
- OPEN (launcher, SONNET-POSIX) unreadable stdin must give a message and >0. `tr a b <&-`
- PURPOSE input up to 1 MiB (no streaming yet). C locale only.
