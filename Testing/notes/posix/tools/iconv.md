# iconv (XCU iconv; XCU 1.4; XBD 12)
Theorem: `iconv_correct`. Page read in full; XBD 6 (charmap files) NOT read.

- DONE `-f LATIN1 -t UTF-8` from stdin: every byte converted; nothing else written. `iconv_correct`
- DONE exit 0 / >0. `iconv_correct`
- PURPOSE the values of `-f` and `-t` are the implementation's: one pair only.
- DONE charmap files (a name with `/`): needed only with `POSIX2_LOCALEDEF`, which we do not claim.
- OPEN `-c` and `-s` accepted (no Latin-1 byte is invalid, so no effect). `iconv -c -f LATIN1 -t UTF-8` gives 1. small
- OPEN `-f` or `-t` left out: the codeset of the locale. `iconv -f LATIN1` gives 1. small (what it does with bytes above 127 is to be decided)
- OPEN `-l`: list the supported codes. `iconv -l` gives 1. small
- OPEN (launcher, SONNET-POSIX) file operands and `-`. `iconv -f LATIN1 -t UTF-8 f` gives 1
- OPEN 1.4 STDERR: a diagnostic for a wrong option or code name. `iconv -f x -t y` is silent. small (needs stderr from the tool)
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `iconv -f LATIN1 -t UTF-8 <&-` gives 0
- DONE `--`; signals: default.
- PURPOSE input up to 1 MiB.
