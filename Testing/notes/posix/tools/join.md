# join (XCU join; XCU 1.4; XBD 12)
Theorem: `join_correct`. Page read in full; XCU 1.4 only its general rules.

- DONE one line for each pair with equal first field: key, rest of file1, rest of file2; all combinations, in input order. `join_correct`
- DONE default: blanks separate, runs count as one, leading ones ignored; output separator one space. `join_correct`
- DONE `-t c`: every c counts, used in the output too. `join_correct`
- DONE `-a 1`, `-v 1`, `-v 2`. `-a` with `-v`: not in the synopsis; refused. `join_correct`
- DONE unsorted input is unspecified. `-` as a file is stdin; `--` ends the options.
- OPEN `-v 1 -v 2` writes all unpaired lines. `printf 'a\n' >f; printf 'c\n' >g; join -v 1 -v 2 f g` prints only `c`, status 0. small
- OPEN `-a 2`, and `-a 1 -a 2`. `join -a 2 f g` gives 1. small
- OPEN `-1 field`, `-2 field`, with the fields before the key then written after it. `join -1 1 f f` gives 1. middle
- OPEN `-o list` (`n.m` and `0`, commas or blanks). `join -o 0 f f` gives 1. middle
- OPEN `-e string` for empty fields of `-o`. `join -e x f f` gives 1. small, with the line above
- OPEN 1.4 STDERR: a diagnostic for a wrong option or number of operands. `join -x f f` is silent. small (needs stderr from the tool)
- DONE exit 0 / >0; a file that cannot be read: message, 2 (launcher). DONE signals: default.
- PURPOSE both files together up to 1 MiB; time lines times lines; C locale only.
