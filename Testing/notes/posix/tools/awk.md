# awk (XCU awk; XCU 1.4; XBD 12)
Theorem: `awk_correct` (the specified result, or "no room", status 2). Page read in full; XBD 9 and XBD 5 NOT read.

- DONE `-F`, `-v`, program, files, `--`; BEGIN, END, expression and range patterns. `awk_correct`
- DONE operators and precedence, strings, numeric strings, comparisons; arrays, `in`, `(i,j) in a`, `delete`; `if while do for break continue next exit`.
- DONE `NF NR FNR FS OFS ORS SUBSEP FILENAME RSTART RLENGTH`, assignment to fields.
- DONE `length substr index split sub gsub match tolower toupper sprintf int`; `printf %d %i %s %c %%` with width, `-`, `0`, precision; extended expressions.
- PURPOSE whole numbers only: `/`, `^` results, fractions in data, `sin cos atan2 exp log sqrt rand srand`, `CONVFMT OFMT`.
- OPEN functions of one's own, `return`. `awk 'function f(x){return x}'`. large
- OPEN `-f progfile` (several, `-`). `awk -f p f`. middle
- OPEN assignment operands `name=value` between files. `awk '{print x}' x=1 f`. middle (launcher and tool)
- OPEN `ARGC`, `ARGV`, and that changing them changes what is read. `awk 'BEGIN{print ARGC}'`. middle; large for the changes
- OPEN `getline` and `getline var` (current input). `awk 'BEGIN{getline; print}'`. middle
- OPEN `nextfile`. small
- OPEN `RS`: another character; empty means paragraphs. `awk 'BEGIN{RS=";"}{print}'`. middle
- OPEN `printf`: `%o %x %X %u`, flags `+ blank #`, `*`. `awk 'BEGIN{printf "%x",255}'`. small
- OPEN `printf %e %f %g` of whole numbers. `awk 'BEGIN{printf "%.2f",3}'`. middle
- OPEN `fflush`. `awk 'BEGIN{fflush()}'`. small
- OPEN `ENVIRON`. small for the language, needs the launcher to pass it
- SYSTEM `print > file`, `>>`, `| cmd`, `close`, `system`, `cmd | getline`, `getline < file`.
- DONE an unreadable file operand ends the run with a message (as the page says).
- OPEN a program without rules for input must not read it (`awk 'BEGIN{print 1}'` waits for stdin to end). small (launcher)
- OPEN (launcher, SONNET-POSIX) unreadable stdin: message, >0. `awk 1 <&-`
- PURPOSE input up to 1 MiB; C locale. Our limits (cells, elements, steps) end with a message.
