# join (XCU join; XCU 1.4; XBD 12)
Theorem: `join_correct`. Page read in full; XCU 1.4 only its general rules.

- DONE one line for each pair with equal join field; all combinations, in input order; the lines written are in the order of the keys. `join_correct`
- DONE default: blanks separate, runs count as one, leading ones ignored (trailing ones leave an empty last field); output separator one space. `join_correct`
- DONE `-t c`: every c counts, used in the output too. `join_correct`
- DONE `-a 1`, `-a 2`, `-v 1`, `-v 2`, each any number of times. `-a` with `-v`: not in the synopsis; refused. `join_correct`
- DONE unsorted input is unspecified. `-` as a file is stdin; `--` ends the options.
- DONE `-1 field`, `-2 field`. `join_correct`
- DONE `-o list` (`n.m` and `0`, a comma or blank between two). `join_correct`
- DONE `-e string` for empty fields of `-o`; without `-o` it does nothing (GNU uses it there too: differs from the text). `join_correct`
- DONE 1.4 STDERR: one line for a refusal (launcher; check.py `join -Z`). It does not say why.
- DONE exit 0 / >0; a file that cannot be read: message, 2 (launcher). DONE signals: default.
- PURPOSE both files together up to 1 MiB; time lines times lines; C locale only.
