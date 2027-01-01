# iconv (XCU iconv; XCU 1.4; XBD 12)
Theorem: `iconv_correct`. Page read in full; XBD 6 (charmap files) NOT read.

- DONE `-f LATIN1 -t UTF-8` from stdin: every byte converted; nothing else written. `iconv_correct`
- DONE exit 0 / >0. `iconv_correct`
- PURPOSE the values of `-f` and `-t` are the implementation's: one pair only.
- DONE charmap files (a name with `/`): needed only with `POSIX2_LOCALEDEF`, which we do not claim.
- DONE `-c` and `-s` accepted (no Latin-1 byte is invalid, so no effect). `iconv_correct`
- DONE `-f` or `-t` left out: the codeset of the C locale, taken to be LATIN1 (ours; GNU's is ASCII); LATIN1 to LATIN1 copies. `iconv_correct`
- DONE `-l`: the two names, one a line (the format is unspecified). `iconv_correct`
- DONE file operands and `-` (launcher)
- DONE 1.4 STDERR: one line for every failure, by the launcher (not proved; `fuzz.py` asserts it)
- DONE unreadable stdin: message, >0 (launcher)
- DONE `--`; signals: default.
- PURPOSE input up to 1 MiB.
