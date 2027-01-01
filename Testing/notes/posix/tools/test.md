# test (XCU test; XCU 1.4; XBD 12)
Theorem: `test_correct`. Page read in full.

- DONE 0 to 4 arguments by the rules of their number; `!`; `-n -z`, one string, `= !=`, `-eq -ne -gt -ge -lt -le`. `test_correct`
- DONE `--` is a string like any other; status 0 / 1 / >1; no output. `test_correct`
- DONE `( x )` and `( op x )`, more than 4 arguments: unspecified.
- OPEN `s1 < s2`, `s1 > s2`. `test a '<' b` (2). small
- OPEN the name `[` with `]` as last argument. `[ x ]`: no such program, `nanobox [ x ]` does not know it. small (build and launcher)
- SYSTEM `-b -c -d -e -f -g -h -L -p -r -S -s -u -w -x`, `-ef -nt -ot`.
- SYSTEM `-t file_descriptor`.
- OPEN 1.4 STDERR: a diagnostic for every error. `test -e a` is silent. small (needs stderr from the tool)
- PURPOSE numbers below 2^40 (POSIX asks for 2147483647); C locale.
