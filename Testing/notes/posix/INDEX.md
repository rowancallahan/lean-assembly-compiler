# POSIX.1-2024: open lines per tool

Sheets: tools/NAME.md. "Compliant" may be said only of a tool with 0 open lines. Not POSIX utilities, no sheet: bytesrev glob rot13 tr1 upper.
Work is a rough grade of all open lines together. Worst line and work are judgment; the count is of `- OPEN` lines.

| tool | open | worst | work |
|---|---|---|---|
| asa | 4 | unreadable stdin gives status 0 | small |
| awk | 13 | no own functions, getline, `-f` | large |
| basename | 2 | `--` printed as the name | small |
| cal | 3 | year alone missing | middle |
| cat | 4 | one bad file stops all output | small |
| cksum | 5 | unreadable stdin: checksum of nothing, status 0 | middle |
| cmp | 4 | required `EOF on NAME` message missing | small |
| comm | 1 | no diagnostic for a wrong option | small |
| cut | 3 | unreadable stdin gives status 0 | small |
| dd | 14 | no `records in/out` report | large |
| diff | 5 | no `-b -c -C -e -f` | large |
| dirname | 2 | `--` refused | small |
| echo | 1 | XSI escapes not interpreted | small |
| expand | 5 | unreadable stdin status 0; no tab list | middle |
| expr | 6 | one operator only, no `:` (in repair) | large |
| false | 0 | - | - |
| fold | 4 | unreadable stdin status 0 | small |
| gettext | 8 | `-e` escapes printed as they are, status 0 | middle |
| grep | 7 | no back-references, no `-f`, one bad file stops all | large |
| head | 6 | seekable stdin not left behind the last line read | middle |
| iconv | 6 | unreadable stdin status 0 | small |
| join | 6 | `-v 1 -v 2` prints file 2's only, status 0 | middle |
| more | 7 | adds name headings when not writing to a terminal | small |
| ngettext | 6 | `+1` picks the plural | small |
| nl | 11 | page delimiter lines numbered as text, status 0 | middle |
| od | 12 | `-t x2 -t c` shows only the last, status 0 | large |
| paste | 4 | `- -` gives wrong output, status 0 | middle |
| patch | 11 | exact place only; no `-c -e -R` | large |
| pathchk | 2 | no diagnostic for a bad name | small |
| printf | 9 | no widths, `%b %o %x`; bad argument gives no output | middle |
| sed | 14 | `a i c y h g x n N P D { } b t :` missing | large |
| sort | 11 | no keys, no `-n -c -m -o` | large |
| strings | 4 | unreadable stdin status 0 | small |
| tail | 5 | unreadable stdin status 0 | middle |
| tee | 3 | unreadable stdin status 0; `-i` without effect | small |
| test | 3 | no `[`, no string `<` `>` | small |
| tr | 4 | `[c*]` taken as plain bytes, status 0 | middle |
| true | 2 | status 2 with stdout closed | small |
| tsort | 6 | a loop gives no message; no `-w` | middle |
| unexpand | 4 | unreadable stdin status 0; no tab list | middle |
| uniq | 5 | unreadable stdin status 0; no `-f -s` | small |
| uudecode | 5 | unusual base64 line breaks lose bytes, status 0 | middle |
| uuencode | 3 | unreadable stdin: empty encoding, status 0 | small |
| wc | 5 | `-w` misses words of control or high bytes | middle |

44 tools, 245 open lines. Nearly all miss a diagnostic on standard error, and unreadable standard input is taken as empty (launcher).
