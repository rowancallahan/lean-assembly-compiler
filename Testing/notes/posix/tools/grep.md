# grep (XCU grep; XCU 1.4; XBD 12)
Theorem: `grep_correct`. Page read up to APPLICATION USAGE; XBD 9 read; differences in `REGEX_SPEC.md`.

- DONE basic and extended expressions, `-F`; several patterns by newline or `-e`; `-i -v -x -n -c -l -q`; output formats with file names and `(standard input)`. `grep_correct`
- DONE status 0 / 1 / >1. Patterns over 65536 parts are refused (our limit).
- OPEN back-references `\1`..`\9` in basic expressions. `echo aa | grep '\(a\)\1'`. large (the matcher is one pass)
- OPEN `-f pattern_file`. `grep -f p f`. small once the launcher gives the file
- OPEN (launcher, SONNET-POSIX) a file that cannot be read: message with its name, go on with the others, then >1. `grep a f nofile`
- OPEN `-q` is 0 if a line is selected, also after such an error. `grep -q a f nofile`. small, needs the line above
- OPEN `-s` only silences the messages for such files (now no output at all). `grep -s a nofile f`. with the line above
- OPEN 1.4 STDERR: a diagnostic for a wrong option or pattern. `grep '[' f` is silent. small
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >1. `grep a <&-`
- PURPOSE input up to 1 MiB; C locale.
