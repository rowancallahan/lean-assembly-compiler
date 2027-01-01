# sed (XCU sed; XCU 1.4; XBD 12)
Theorem: `sed_correct`. Page read up to APPLICATION USAGE; XBD 9 read; see `REGEX_SPEC.md`. `unproved/sed2.lean` has most missing commands, without proof.

- DONE `-n -E -e`, file operands as one stream; line, `$`, `/re/`, `\cREc` addresses, ranges, `!`; `;` and blanks between commands. `sed_correct`
- DONE `d p q =`; `s` with any delimiter, `&`, `\1`..`\9`, newline in the new text, flags `g p n`.
- DONE `{ }`, nested, with addresses and `!`; a `}` may follow a command directly (GNU the same). `sed_correct`. OPEN within it: a block that starts in one `-e` and ends in another. small
- DONE `a\`, `i\` and `c\` with text over several lines; a backslash in the text is dropped and the next character is literal (GNU the same, except that GNU also takes `i text` on one line, which is not POSIX and is refused here). `sed_correct`
- DONE `a\` with its text, written when the line is done with, also after `d` and `q`. `sed_correct`
- OPEN a text, or `{ }`, that goes on in the next `-e`. `sed -e 'a\' -e x`. waits for nano (LIMITS.md, "One list, not two")
- DONE `h H g G x`; `#` comments; `#n` on the first line of the first script. `sed_correct`
- DONE `P`. `sed_correct`
- DONE `n N D`. `N` on the last line quits without writing the pattern space, as the text says (GNU writes it). After `D` nothing is read, so text of `a` waits until a line is read or the script quits (GNU writes it at the restart); a range ending at `$` is judged again at the restart (GNU differs in one such case). A run that `D` starts again more than 2^32 times ends with status 4. `sed_correct`
- DONE `: b t`. A label is portable filename characters and ends at blanks, `;`, newline or `}` as in GNU (the text leaves `;` unspecified); other characters, a label twice (GNU takes it) and a label that is nowhere are refused. `t` is reset by every line that is read, also by `n` and `N`, as the text says (GNU: only at a new cycle). Branches and restarts by `D` share a limit of 2^32, then status 4. `sed_correct`
- DONE `y`, with `\n`, `\\` and the delimiter behind a backslash (GNU the same); a byte twice in the first string: the first counts (POSIX: undefined). A backslash before another character is refused (POSIX: undefined). `sed_correct`
- DONE `l`, folded at 69 characters and a backslash (GNU the same; the width is not set by POSIX). `sed_correct`
- DONE `s` flag `i` (ASCII letters, as the C locale; GNU the same). `sed_correct`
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
- DONE any byte but newline and backslash is a delimiter of `s` and `\cREc`. `sed_correct`
- OPEN the delimiter written with a backslash inside the pattern or the new text, if it is a letter, digit, `_` or a sign that the backslash changes, is refused; POSIX: it is that character. `sed 's+a\++b+'`. small
- DONE a range whose first address is a line number begins only at that line, also when `n` or `N` has passed it (GNU begins it later). `sed_correct`
- TEXT blanks before the flags of `s` (`s/b/x/ p`): the text puts the flags directly behind the last delimiter; refused (GNU takes the blank).
