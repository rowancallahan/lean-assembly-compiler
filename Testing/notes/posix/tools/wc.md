# wc (XCU wc; XCU 1.4; XBD 12)
Theorem: `wc_correct`. Page read up to APPLICATION USAGE; XBD 5 and 7 NOT read.

- DONE lines, words, bytes of stdin; `-l -w -c`, only what is asked, in that order, no name. `wc_correct`
- DONE `-m`: one byte is one character in the C locale. `wc_correct`
- DONE a word is any run without white space. `wc_correct`; `wcmodel.py` in fuzz.py (GNU counts only words with a visible character)
- DONE file operands, `-` is stdin. `wc_correct`, check.py `wc a b`
- DONE each file's name behind its numbers, and a `total` line for more than one. `wc_correct`
- OPEN no `total` line if only one of several operands can be read. `wc a nofile`. middle (the block must say that one failed)
- DONE 1.4: after a file that cannot be read the others go on, then 1 (launcher).
- DONE 1.4 STDERR: one line for every error (launcher). It does not say which option.
- DONE unreadable stdin: message, >0 (launcher; check.py `wc <&-`).
- PURPOSE numbers padded as the GNU one pads them (the format of the standard has one space). Input up to 1 MiB; C locale.
