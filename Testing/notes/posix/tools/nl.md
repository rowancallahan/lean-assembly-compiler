# nl (XCU nl (XSI); XCU 1.4; XBD 12)
Theorem: `nl_correct`. Page read in full; XBD 9 (regular expressions) NOT read.

- DONE `-b a|t|n`, default `t`; `-w -s -v -i` with defaults 6, tab, 1, 1; number right aligned. `nl_correct`
- OPEN logical pages: lines `\:\:\:`, `\:\:`, `\:` start header, body, footer and are not copied; numbering starts again. `printf '\\:\\:\n' | nl` (the line is numbered as text, status 0). middle
- OPEN `-h type`, `-f type` (default `n`). `nl -h a`. small, with the line above
- OPEN `-p`: no restart at a page. `nl -p`. small, with the line above
- OPEN `-d delim`, one or two characters. `nl -d ab`. small, with the line above
- OPEN `-b pBRE` (also for `-h -f`). `nl -b pa`. middle (lib/Pat)
- OPEN `-l num`: that many empty lines count as one. `nl -l 2`. small
- OPEN `-n ln|rn|rz`. `nl -n rz`. small
- OPEN a line without number: no number and no separator; we write blanks of their width (GNU does too). `printf '\n' | nl`. small
- OPEN (launcher, SONNET-POSIX) file operand, `-`. `nl file`
- OPEN 1.4 STDERR: a diagnostic for every error. `nl -b q` is silent. small (needs stderr from the tool)
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `nl <&-` (status 0, as for empty input)
- PURPOSE `-w` up to 4096, `-i` up to 2^30; input up to 1 MiB; C locale.
