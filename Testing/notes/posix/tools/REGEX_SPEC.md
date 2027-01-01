# What a pattern means: the lines to check by hand

## To read: 211 lines
| lines | what they say |
|---|---|
| `proofs/Fits.lean` 4-12 `Pat` | A pattern is: nothing, the empty text, one byte of a set, a condition on a place, a group mark, one after the other, either, or `lo` to `hi` times. |
| 13-17 `Times` | n times a pattern is n pieces, one behind the other, each fitting it. |
| 18-27 `Fits` | When a pattern fits the piece `m` between `a` and `b`, case by case. |
| 28-29 `Contains` | A line contains a pattern if some piece of it fits. |
| `proofs/Class.lean` 1-11 | The bytes of `[:alpha:]` and the other eleven classes (C locale). |
| `proofs/Reading.lean` 4-17 | Basic, extended or plain; word bytes; `-i`; start and end of the line. |
| 20-60 | `[ ]`: single characters, `[.c.]`, `[=c=]`, ranges, classes, where `-` and `]` may stand. |
| 63-128 | The signs; `\{N,M\}`; what a backslash means. |
| 131-150 `sign'` | Which character is special where (`*`, `^`, `$`, `(`, `|`, `+`, `?`, `{`). |
| 153-168 `readPat`, `patternOf` | Signs are put together: a repetition binds to the last one, then sequence, then `|`; a newline is `|`. |
| `proofs/grep.lean` `framed` (3 lines) | `-x`: start, pattern, end; `-w`: no word byte before or after. |

## Ten examples (lines in, lines out; ours and GNU agree)
| command | input lines | selected | XBD 9 |
|---|---|---|---|
| `a*` | `b`, `aa` | both | 9.3.6: `*` is zero or more, so every line has a match. |
| `aa*` | `b`, `aa` | `aa` | 9.3.6: concatenation; one `a`, then any number. |
| `aa.*` | `a`, `ab` | none | 9.3.4: `.` is any character; two are needed after no `a`-`a` pair. |
| `^ab$` | `ab`, `xab`, `abx` | `ab` | 9.3.8: anchored at both ends, only the whole string. |
| `[^a-z]` | `abc`, `B` | `B` | 9.3.5: `^` first inverts the list. |
| `-x 'a\{2,3\}'` | `a`, `aa`, `aaaa` | `aa` | 9.3.6: `\{m,n\}` is m to n occurrences. |
| empty pattern | `a`, empty | both | not in XBD 9; XCU grep: an empty pattern matches every line. |
| `*a` | `*a`, `a` | `*a` | 9.3.3: `*` first in a basic expression is an ordinary character. |
| `-w cat` | `cat`, `concat`, `cat!` | `cat`, `cat!` | not in POSIX (GNU). |
| `-x '\(ab\)*'` | `ab`, `abab` | both | 9.3.6: a repeated subexpression. |

## Who uses these lines
`grep`, `sed`, `awk` (`lib/Pat`). `expr` (`:` is not implemented), `nl` use no patterns; there is no `csplit`.

## Which piece `sed` takes
The leftmost, and of those the longest: `Best` (`proofs/Longest.lean` 46-47), and `firstMatch_some` (l. 234) and `firstMatch_none` (l. 243) say that `firstMatch` is it. `sed_correct` is stated with `firstMatch` (`SedSpec.lean`, `Subst.on`).
Groups `\1`..`\9`: `Pat.group` (`proofs/Groups.lean`, rule in its header: from left to right each part as long as possible). `(a|ab)(c|bcd)(d*)` on `abcd` gives `ab,c,d` (POSIX; GNU gives `a,bcd,`).

## Differences from XBD 9 (read in full)
Wrong:
1. **Back-references `\1`..`\9` in a pattern are refused** (9.3.6, required in basic expressions).
2. **`*?` `+?` `??` `{m,n}?` in extended expressions** (9.4.6, new in 2024: shortest match) are read as a repetition of a repetition, so longest. `echo aaa | sed -E 's/a*?/x/'` gives `x`, must give `xaaa`. Same lines selected by `grep`. GNU has the same fault.
3. **A group inside a repeated group keeps the text of an earlier round** (9.3.6: it must then not match). `echo ab | sed -E 's/((a)|b)*/[\1,\2]/'` gives `[b,a]`, must give `[b,]`. GNU has the same fault.

Choices where POSIX leaves it open or says undefined:
- `\?` `\+` `\|` in basic expressions act as in extended ones (implementation-defined, as GNU).
- `\w \W \s \S \< \> \b \B`: GNU's meanings (undefined in POSIX).
- A reversed range, a stray `[`, `[a-m-o]`: refused.
- `*` first in an extended expression repeats the empty text.
- `sed`, `awk`: `\n \t \r \a \f \v` are that byte, also in `[ ]`, where POSIX has a backslash as an ordinary character (GNU the same; XCU sed requires `\n`).
- Repetitions are limited only by a room of 65536 for the whole pattern (POSIX needs at least 255).
