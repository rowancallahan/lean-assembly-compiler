# wc (XCU wc; XCU 1.4; XBD 12)
Theorem: `wc_correct`. Page read up to APPLICATION USAGE; XBD 5 and 7 NOT read.

- DONE lines, words, bytes of stdin; `-l -w -c`, only what is asked, in that order, no name. `wc_correct`
- DONE `-m`: one byte is one character in the C locale. `wc_correct`
- OPEN a word is any run without white space; we need a visible ASCII character in it. `printf '\001 \200\n' | wc -w` (2; we write 0). small
- OPEN (launcher, SONNET-POSIX) file operands, `-`. `wc file`
- OPEN each file's name behind its numbers, and a `total` line for more than one. `wc a b`. middle, with the line above
- OPEN 1.4 STDERR: a diagnostic for every error. `wc -Z` is silent. small (needs stderr from the tool)
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `wc <&-` (status 0, as for empty input)
- PURPOSE numbers padded to 7 places, as the real one. Input up to 1 MiB; C locale.
