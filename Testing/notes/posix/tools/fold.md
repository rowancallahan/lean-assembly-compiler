# fold (XCU fold; XCU 1.4; XBD 12)
Theorem: `fold_correct`. Page read in full; XCU 1.4 only its general rules.

- DONE newlines inserted so that each piece is as wide as possible and at most the width; default 80. `fold_correct`
- DONE `-w width`, `-b` (bytes), `-s` (after the last blank that fits, else no effect). `fold_correct`
- DONE without `-b`: backspace one column back (not below 0), carriage return to column 0, tab to the next multiple of 8. `fold_correct`
- DONE no newline directly before or after a backspace or carriage return, without `-s`, for widths of 8 or more (below a tab's width: undefined).
- OPEN the same with `-s`: the break after a blank can fall directly before one. `printf 'aaa \bbbbb\n' | fold -s -w 5` (before `\b`), `printf 'ab \rcdefgh\n' | fold -s -w 3` (before `\r`). small
- DONE a character wider than the width: undefined. Bytes are characters here, none is split.
- OPEN (launcher, SONNET-POSIX) file operands and `-`. `fold f` gives 1
- OPEN 1.4 STDERR: a diagnostic for a wrong option or width. `fold -q` is silent. small (needs stderr from the tool)
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `fold <&-` gives 0
- DONE exit 0; `--`; signals: default.
- PURPOSE input up to 1 MiB; width up to 2^40. C locale only.
