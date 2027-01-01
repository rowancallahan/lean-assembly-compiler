# test (XCU test; XCU 1.4; XBD 12)
Theorem: `test_correct`. Page read in full.

- DONE 0 to 4 arguments by the rules of their number; `!`; `-n -z`, one string, `= !=`, `-eq -ne -gt -ge -lt -le`. `test_correct`
- DONE `--` is a string like any other; status 0 / 1 / >1; no output. `test_correct`
- DONE `( x )` and `( op x )`, more than 4 arguments: unspecified.
- DONE `s1 < s2`, `s1 > s2`: byte order (C locale). GNU coreutils 9.4 `/usr/bin/test` has neither; bash has both. `test_correct`
- DONE the name `[` with `]` as last argument (build.sh and the launcher, not proved)
- SYSTEM `-b -c -d -e -f -g -h -L -p -r -S -s -u -w -x`, `-ef -nt -ot`.
- SYSTEM `-t file_descriptor`.
- DONE 1.4 STDERR: one line for every failure, by the launcher (not proved; `fuzz.py` asserts it)
- PURPOSE numbers below 2^40 (POSIX asks for 2147483647); C locale.
