# cmp (XCU cmp; XCU 1.4; XBD 12)
Theorem: `cmp_correct`. Page read in full; XCU 1.4 only its general rules.

- DONE no output for equal files; else `FILE1 FILE2 differ: char N, line M`, both from 1. `cmp_correct`
- DONE `-s`: nothing written when the files differ. `cmp_correct`
- DONE exit 0 same, 1 different (also if one is the start of the other), 2 error. `cmp_correct`
- DONE `-` as file1 or file2 is stdin; `--` ends the options.
- OPEN `-l`: for every differing byte its number and both values in octal. `cmp -l f g` gives 2. small
- OPEN STDERR: `cmp: EOF on NAME` (more text may follow after a blank) when one file is the start of the other, without `-s`; with `-l` for different lengths. `printf 'a\nb\n' >f; printf 'a\n' >g; cmp f g` is silent, status 1. small (needs stderr from the tool)
- DONE 1.4 STDERR: one line for a refusal (launcher; check.py `cmp -Z`). It does not say why.
- DONE closed stdin is an error, >1 (launcher; check.py `cmp a - <&-`).
- DONE a file that cannot be read: message, 2 (launcher). DONE signals: default.
- PURPOSE both files together up to 1 MiB. C locale only.
