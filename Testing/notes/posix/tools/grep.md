# grep (XCU grep; XCU 1.4; XBD 12)
Theorem: `grep_correct`. Page read up to APPLICATION USAGE; XBD 9 read; differences in `REGEX_SPEC.md`.

- DONE basic and extended expressions, `-F`; several patterns by newline or `-e`; `-i -v -x -n -c -l -q`; output formats with file names and `(standard input)`. `grep_correct`
- DONE status 0 / 1 / >1. Patterns over 65536 parts are refused (our limit).
- OPEN back-references `\1`..`\9` in basic expressions. `echo aa | grep '\(a\)\1'`. large (the matcher is one pass)
- OPEN `*?` `+?` `??` `{m,n}?` with `-E` (which lines are selected is the same as for the longest): refused. `echo a | grep -E 'a*?'`. small
- OPEN `-f pattern_file`. `grep -f p f`. small once the launcher gives the file
- DONE a file that cannot be read: message with its name, go on, status 2; `-q` is still 0 if a line is selected (launcher).
- OPEN (launcher, SONNET-POSIX) `-s` must silence those messages. `grep -s a nofile f` still prints one. small
- DONE a line on standard error for a wrong option or pattern (launcher).
- DONE unreadable standard input: message, status 2 (launcher).
- PURPOSE input up to 1 MiB; C locale.
- OPEN `-E` with `-F` must be an error (the synopsis allows one). `grep -E -F a f`. small (found by check.py)
