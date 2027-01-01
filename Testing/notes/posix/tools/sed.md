# sed (XCU sed; XCU 1.4; XBD 12)
Theorem: `sed_correct`. Page read up to APPLICATION USAGE; XBD 9 read; see `REGEX_SPEC.md`. `unproved/sed2.lean` has most missing commands, without proof.

- DONE `-n -E -e`, file operands as one stream; line, `$`, `/re/`, `\cREc` addresses, ranges, `!`; `;` and blanks between commands. `sed_correct`
- DONE `d p q =`; `s` with any delimiter, `&`, `\1`..`\9`, newline in the new text, flags `g p n`.
- DONE `{ }`, nested, with addresses and `!`; a `}` may follow a command directly (GNU the same). `sed_correct`. OPEN within it: a block that starts in one `-e` and ends in another. small
- DONE `a\`, `i\` and `c\` with text over several lines; a backslash in the text is dropped and the next character is literal (GNU the same, except that GNU also takes `i text` on one line, which is not POSIX and is refused here). `sed_correct`
- DONE `a\` with its text, written when the line is done with, also after `d` and `q`. `sed_correct`
- OPEN a text that goes on in the next `-e`. `sed -e 'a\' -e x`. small
- DONE `h H g G x`; `#` comments; `#n` on the first line of the first script. `sed_correct`
- DONE `P`. `sed_correct`
- OPEN `n N D`. `sed 'N;P;D'`. middle
- OPEN `: b t`. `sed ':a;b'`. middle
- OPEN `y/a/b/`. small
- OPEN `l`. small
- OPEN `s` flag `i`. `sed s/A/x/i`. small
- OPEN empty expression means the last one used. `sed '/a/s//x/'`. middle
- OPEN back-references in the pattern. `sed 's/\(a\)\1/x/'`. large
- OPEN `-f script_file`. `sed -f s f`. small once the launcher gives the file
- SYSTEM `r`, `w`, `s///w`: files named inside the script.
- OPEN (launcher, SONNET-POSIX) a file that cannot be read: message, go on, >0. `sed p nofile f`
- DONE a line on standard error for a wrong script or option (launcher).
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `sed p <&-`
- PURPOSE input up to 1 MiB; C locale.
- OPEN `*?` `+?` `??` `{m,n}?` must take the shortest match; now refused. `echo aaa | sed -E 's/a*?/x/'`. middle
- DONE a group inside a repeated group forgets an earlier round (XBD 9.3.6; GNU keeps it). `sed_correct`
- DONE a round of a repetition that is not needed does not match the empty string (XBD 9.3.6); GNU sometimes does: `echo aab | sed 's/^\(a*\)\{1,3\}b/<\1>/'` gives `<aa>`, GNU `<>`. `sed_correct`
- OPEN a letter, digit or blank as the delimiter of `s` or of `\cREc` is refused; POSIX allows any character but backslash and newline. `sed s9a9b9`. small (found by the toybox/busybox suites)
