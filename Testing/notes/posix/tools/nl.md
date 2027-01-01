# nl (XCU nl (XSI); XCU 1.4; XBD 12)
Theorem: `nl_correct`. Page read in full; XBD 9 (regular expressions) NOT read.

- DONE `-b -h -f a|t|n` (defaults t, n, n); `-w -s -v -i` with defaults 6, tab, 1, 1; `-v` may be negative. `nl_correct`
- DONE logical pages: lines `\\:\\:\\:`, `\\:\\:`, `\\:` start header, body, footer and give an empty line. "Line numbering shall be reset at the start of each logical page": the page starts at its header. GNU also restarts at body and footer: differs from the text. `nl_correct`
- DONE `-n ln|rn|rz`. `nl_correct`
- DONE `-p`: no restart at a page. `nl_correct`
- DONE `-d delim`, one or two characters; more or none are refused (unspecified). `nl_correct`
- DONE `-b pBRE` (also for `-h -f`): the lines that contain a piece fitting the basic regular expression are numbered. The empty expression numbers all (undefined in the text). `nl_correct`
- DONE `-l num`: of that many adjacent empty lines the last is numbered (with type a). `nl_correct`
- DONE a line without number is written alone. The text: "When line numbers are suppressed for a portion of the page; the <separator> is also suppressed", format "<empty>". GNU writes blanks: differs from the text. `nl_correct`
- DONE file operands (launcher, not proved; check.py `nl a`, fuzz_launcher.py).
- DONE 1.4 STDERR: one line for a refusal (launcher; check.py `nl -Z`). It does not say why.
- DONE unreadable stdin: message, >0 (launcher; check.py `nl <&-`).
- PURPOSE `-w` up to 4096, `-i` up to 2^30; input up to 1 MiB; C locale.
