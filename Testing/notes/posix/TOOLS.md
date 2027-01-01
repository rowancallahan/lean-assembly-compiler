# The utilities of XCU, and what we have

Read: **POSIX.1-2024** (Issue 8): the SYNOPSIS and EXIT STATUS of the utilities we have, XCU 1.4 (defaults), XCU 2.8
(shell errors and statuses), XBD 12 (option syntax), and single sentences of some utility pages. Not every sentence of every
page was read, so the "lack" column may be short of things; **no utility here is claimed to conform**. **R** = read in 2024,
**M** = from memory. The 155 names are those of the 2024 utility index (**R**; they match `Testing/programs/cli/POSIX.md`
exactly); the shell's special built-ins are not among them; many utilities belong to options (XSI, UP, FR ..).

Where: **T** command line tools, keep_round1_tools `Testing/programs/cli/tools/NAME.lean` (this branch has an older set without
awk, diff, patch and with fewer options). **S** the trusted screen, keep_round1_gpl-os `spec/Session.lean`, `spec/Operands.lean`
(read, not run). **F** file programs of LeanBox, keep_round1_files `files/process/` (read, not run).
Errors: compare with ERRNO.md part B. **P** = on purpose.

## On purpose, for all tools
* A file name that begins with `-` is refused (S). A file never runs. An unknown tool or variable is refused before anything runs.
* awk has whole numbers only. No streaming: all input is read first, at most 1 MiB (T), 900,000 bytes (S).
* No locales: everything is the POSIX (C) locale.

## What XCU 1.4 asks of every utility, unless its page says otherwise (**R**)
* An unknown option or a missing option-argument: a message on standard error, status >0.
* An operand (file ..) that cannot be handled: message, **go on with the next**, final status >0.
* A message on standard error whenever an error occurs.
* `-t4` must be accepted where `-t 4` is written (ours do, in the cases tried). `--` ends the options (XBD 12.2 guideline 10);
  a utility with operands and no options takes a first `--` and drops it.

## In all T tools, not on purpose
* **No diagnostic on standard error** for wrong options, operands or content; only the launcher's few lines, which name no file
  (`cannot read a file, or input over 1 MiB`) and no utility.
* Launcher failures are status 2, also where the utility's own errors are 1.
* `--help` and such are not there (POSIX does not require them).

| utility | where | have | lack (required) | exit status: POSIX; ours | stderr | deviations |
|---|---|---|---|---|---|---|
| admin | - | | all: SCCS: writes history files | | | |
| alias | - | | all: state of the shell | | | |
| ar | - | | all: listing an archive (-t, -p); writing one needs files | | | |
| **asa** | T S | - | file operands | 0/>0; ok | none | `--` refused |
| at | - | | all: processes, the time | | | |
| **awk** | T | -F -v program file.. | -f progfile; own functions, getline, system, redirection | 0/>0, `exit n`; ours 2 for refusals | reasons | **P** whole numbers only |
| **basename** | T S | string [suffix] | - | 0/>0; ok | none | `--` printed as the name |
| batch | - | | all: processes, the time | | | |
| bc | - | | all: a language, numbers of any length | | | |
| bg | - | | all: state of the shell | | | |
| c17 | - | | all: a compiler | | | |
| **cal** | T S | month year | no operands (today); year alone | 0/>0; ours 64 for no operands | none |  |
| **cat** | T S F | file.., - | -u | 0/>0; ours 2 where GNU 1 | launcher | one bad file: nothing; F: no options, no stdin check read |
| cd | - | | all: state of the shell | | | |
| cflow | - | | all: a C reader | | | |
| chgrp | - | | all: file properties | | | |
| chmod | - | | all: file properties | | | |
| chown | - | | all: file properties | | | |
| **cksum** | T S | (stdin) | file operands | 0/>0; **0 on unreadable stdin** | none | `--` refused |
| **cmp** | T S | -s, two files, - | -l | 0/1/>1; ok | launcher only; **required `cmp: EOF on NAME` missing** (R) |  |
| **comm** | T S | -123 | (-) | 0/>0; unsorted input: ours 0, GNU 1 (unspecified, R) | none |  |
| command | - | | all: state of the shell, processes | | | |
| compress | - | | all: the coder alone (LZW), stdin to stdout; no file replaced | | | |
| **cp** | F | source target | -P -f -i -p -R -H -L, many sources, directory target | 0/>0; ours 1 | one line, on the output (no stderr) | only FAT 8.3 names |
| crontab | - | | all: processes, the time | | | |
| csplit | - | | all: cutting works, but it writes many files | | | |
| ctags | - | | all: a C reader | | | |
| **cut** | T S | -b -c -f -d -s (stdin) | -n; file operands | 0/>0; ok | none | repeated option accepted |
| cxref | - | | all: a C reader; only with much work | | | |
| date | - | | all: the time | | | |
| **dd** | T | bs= skip= count= conv=lcase,ucase | if= of= ibs= obs= cbs= seek=, other conv= | 0/>0; ok | **no `records in/out`** (R: required) | plain numbers only |
| delta | - | | all: SCCS: writes history files | | | |
| df | - | | all: file system information | | | |
| **diff** | T S | -u -U, normal, two files | -c -C -e -f -b -r; -, directories | 0/1/>1; ok | none | -q not POSIX; binary as text |
| **dirname** | T S | string | - | 0/>0; ok | none | `--` refused |
| **du** | S | dirs, or a list on input | -a -s -k -x -H -L | 0/>0; S: status of the listing | screen message | counts bytes, not 512-byte blocks (R: default unit is 512) |
| **echo** | T S | strings | escapes (XSI) | 0/>0; ok | none | `-n` printed (implementation-defined, R) |
| ed | - | | all: an editor | | | |
| env | - | | all: the environment, processes | | | |
| ex | - | | all: an editor | | | |
| **expand** | T S | -t N | tab list; file operands (T) | 0/>0; **0 on unreadable stdin** | none |  |
| **expr** | T S | `A`, `A op B`, `( A )` | `:`, more than one operator, precedence | 0/1/2/>2; ours 2 for what it cannot | none | numbers below 2^40; `--` refused |
| **false** | T S | - | - | >0; ok | - |  |
| fc | - | | all: state of the shell | | | |
| fg | - | | all: state of the shell | | | |
| file | - | | all: kind from the first bytes; needs a file and its metadata too | | | |
| **find** | S | directories | -H -L and all primaries (-name, -type, -print ..) | 0/>0 | screen message | lists all that is below |
| **fold** | T S | -b -s -w | file operands (T) | 0/>0; **0 on unreadable stdin** | none |  |
| fuser | - | | all: other processes | | | |
| gencat | - | | all: reads text, writes a binary catalogue file | | | |
| get | - | | all: SCCS: writes files | | | |
| getconf | - | | all: the system's limits | | | |
| getopts | - | | all: the parsing is bytes in, bytes out; as a tool it sets shell variables | | | |
| **gettext** | T S | [domain] msgid | -d -e -E -n -s, message catalogues (R) | 0/>0; ok | none | always as without a catalogue |
| **grep** | T S | -E -F -c -l -q -i -n -s -v -x -e, files; also -G -w -h -H | -f; back-references in basic patterns | 0/1/>1; **-q with a match and a bad file: 2, must be 0** | none; **no message for a missing file** | one bad file: no output; pattern size limit |
| hash | - | | all: state of the shell | | | |
| **head** | T S | -n -c (stdin in T; files in S) | file operands (T) | 0/>0; **0 on unreadable stdin** | none | |
| **iconv** | T S | -f LATIN1 -t UTF-8 | -c -s -l, other codes, files (T) | 0/>0; ok | none | one code pair |
| id | - | | all: users and groups | | | |
| ipcrm | - | | all: shared memory | | | |
| ipcs | - | | all: shared memory | | | |
| jobs | - | | all: state of the shell | | | |
| **join** | T S | -t -a 1 -v, two files | -a 2 -e -o -1 -2 | 0/>0; ok | launcher only | **-v 1 -v 2 shows only one** |
| kill | - | | all: signals | | | |
| lex | - | | all: a compiler | | | |
| link | - | | all: links | | | |
| ln | - | | all: links | | | |
| locale | - | | all: the environment, files | | | |
| localedef | - | | all: writing files | | | |
| logger | - | | all: the system log | | | |
| logname | - | | all: users | | | |
| lp | - | | all: a printer | | | |
| **ls** | S F | names | all options (-a -l -1 -R -d ..) | 0/>0 | screen message / one line | own output format |
| m4 | - | | all: a language | | | |
| mailx | - | | all: mail, terminal | | | |
| make | - | | all: a language, processes | | | |
| man | - | | all: files, a formatter | | | |
| mesg | - | | all: terminal | | | |
| **mkdir** | F | dir | -p -m | 0/>0; ours 1 | one line on output | 8.3 names |
| mkfifo | - | | all: creating files | | | |
| **more** | T | file.. | -c -e -i -s -u -n -p -t; paging | 0/>0; ok | none | not for a terminal |
| msgfmt | - | | all: text in, binary out | | | |
| **mv** | F | source target | -i -f; other directory; many sources | 0/>0; ours 1 | one line on output | **P?** same directory only |
| newgrp | - | | all: users, processes | | | |
| **ngettext** | T S | [domain] id plural n | as gettext | 0/>0; ok | none |  |
| nice | - | | all: processes | | | |
| **nl** | T S | -b a/t/n -w -s -v -i | -p -d -f -h -l -n, -b pREGEX | 0/>0; **0 on unreadable stdin** | none | no logical pages |
| nm | - | | all: the same: reads an object file | | | |
| nohup | - | | all: processes | | | |
| **od** | T S | -A -t -b -c -v, one format | -j -N -d -o -s -x, offset, several -t, widths 4 and 8, float | 0/>0; **0 on unreadable stdin** | none | **several -t: last only, status 0** |
| **paste** | T S | -d -s, exactly two files | 1 or >2 files (R: at least 12) | 0/>0; ok | launcher only | **`- -` wrong** |
| **patch** | T S | -n -u -s, -o - FILE | -b -c -e -l -N -R -d -D -i -p -r; writing the file | 0/1/>1; ok, but 1 leaves no reject file | none | **P** exact place only; file never written |
| **pathchk** | T S | -p -P | checks against the file system | 0/>0; **without -p always 1** | **none** (a message per bad name is wanted, R) |  |
| pax | - | | all: directories, writing files | | | |
| pr | - | | all: without the date in the header | | | |
| **printf** | T S | %s %c %d %i %%, escapes | widths, precision, flags, %b %o %u %x %X, hex/octal/quote arguments | 0/>0; ok | **none** (R: required) | **on a bad argument no output** |
| prs | - | | all: SCCS: reads history files | | | |
| ps | - | | all: processes | | | |
| pwd | - | | all: the current directory | | | |
| read | - | | all: state of the shell | | | |
| readlink | - | | all: links | | | |
| realpath | - | | all: links, the current directory | | | |
| renice | - | | all: processes | | | |
| **rm** | F | file | -d -f -i -R -r -v, many | 0/>0; ours 1 | one line on output | **P** rm and rmdir apart |
| rmdel | - | | all: SCCS: writes history files | | | |
| **rmdir** | F | dir | -p, many | 0/>0; ours 1 | one line on output |  |
| sact | - | | all: SCCS: files | | | |
| sccs | - | | all: SCCS: processes | | | |
| **sed** | T S | -n -e; d p q = s; addresses; files | -f; a b c D g G h H i l n N P r t w x y : { } #; s flag i | 0/>0; ok | none | **P** w and r: a file is never written; `sed2` (unproved) has most |
| **sh** | S | quotes, pipes, ; && \|\| if for x=, <, * ? | see files/spec/SHELL.md | 127/126 never given; ours 2 (R 2.8.2) | screen messages | **P** a file never runs; no `>`, no while; unknown tool/variable refused |
| sleep | - | | all: the time | | | |
| **sort** | T S | -r -u, whole lines | -m -o -b -d -f -i -n -t -k -c -C; file operands (T) | 0/1/>1; ours 2; **0 on unreadable stdin** | none | size limit |
| split | - | | all: cutting works, but it writes many files | | | |
| **strings** | T S | -a -n | -t; file operands (T) | 0/>0; ok | none |  |
| strip | - | | all: bytes in, bytes out on an object file; the format is work | | | |
| stty | - | | all: terminal | | | |
| tabs | - | | all: terminal | | | |
| **tail** | T S | -n -c | -f -r; file operand (T) | 0/>0; **0 on unreadable stdin** | none |  |
| talk | - | | all: terminal, network | | | |
| **tee** | T | -a -i | **file operands** | 0/>0; 1 for an operand | none | **P** writes no file; -i effect not checked |
| **test** | T S | strings, numbers, ! ( ), 4 arguments | all file tests, `[`, string < > | 0/1/>1; ok | none | no -a -o, as POSIX since 2024 (R) |
| time | - | | all: processes, the time | | | |
| timeout | - | | all: processes, the time | | | |
| **touch** | F | file | -a -c -m -r -t -d, many | 0/>0; ours 1 | one line on output | no times |
| tput | - | | all: terminal, a table of terminals | | | |
| **tr** | T S | -c -C -d -s, ranges, classes, escapes | [=c=], [x*n] | 0/>0; ok | none | **[c*] taken literally**; bad class in SET1 accepted |
| **true** | T S | - | - | 0; **2 if stdout is closed** | launcher |  |
| **tsort** | T S | (stdin) | -w, file operand | 0/>0, with -w the number of cycles; ok | **none** (a cycle must be named on stderr, R) | any right order |
| tty | - | | all: terminal | | | |
| type | - | | all: state of the shell | | | |
| ulimit | - | | all: state of the shell | | | |
| umask | - | | all: state of the shell | | | |
| unalias | - | | all: state of the shell | | | |
| uname | - | | all: the system's name | | | |
| uncompress | - | | all: the decoder alone, stdin to stdout | | | |
| **unexpand** | T S | -a -t N | tab list; file operands (T) | 0/>0; **0 on unreadable stdin** | none |  |
| unget | - | | all: SCCS: files | | | |
| **uniq** | T S | -c -d -u | -f -s, input and output operands | 0/>0; **0 on unreadable stdin** | none | **P?** never writes the output file |
| unlink | - | | all: removing files | | | |
| uucp | - | | all: network, files | | | |
| **uudecode** | T | (stdin to stdout) | -o, file operand, writing the named file | 0/>0; ok | none | **P** writes no file |
| **uuencode** | T | -m name | file operand, the real mode | 0/>0; ok | none | mode always 644 |
| uustat | - | | all: network, files | | | |
| uux | - | | all: network, processes | | | |
| val | - | | all: SCCS: history files | | | |
| vi | - | | all: an editor | | | |
| wait | - | | all: processes | | | |
| **wc** | T S | -c -m -l -w (stdin in T) | file operands (T) | 0/>0; **0 on unreadable stdin** | none | -m counts bytes (right for POSIX locale) |
| what | - | | all: search for `@(#)` in the input | | | |
| who | - | | all: users, files | | | |
| write | - | | all: terminal | | | |
| xargs | - | | all: processes | | | |
| xgettext | - | | all: a C reader | | | |
| yacc | - | | all: a compiler | | | |
| zcat | - | | all: the same decoder | | | |

# The gaps, in order

## (a) Wrong against POSIX and cheap to repair (launcher `cli_x86.c` or a few lines; commands in CHECKS.md)
1. Unreadable stdin: status 0, empty result. One `ferror` test, as the files have. **Silent wrong answer.**
2. `od` with two `-t`, `paste - -`, `join -v 1 -v 2`, `tr '[c*]'`: wrong output with status 0. Refuse until done.
3. `grep -q` with a match must exit 0 despite a bad file.
4. One bad file operand must not stop the others (`cat grep sed awk`): message with the name, go on, exit >0.
5. Say why on stderr, with utility and operand. Needed for nearly every refusal; `awk` already has the mechanism
   (`-- status: reason`). `cmp`'s `EOF on` line is fixed text.
6. `--` in `basename dirname expr cksum asa`.
7. `true` with stdout closed: do not fail when there is nothing to write.
8. `pathchk` without `-p`: status 1 for a good name.

## (b) Missing and easy (no system needed)
1. **File operands for the stdin-only tools** (`cksum cut dd expand fold head iconv nl od sort strings tail tsort unexpand uniq wc asa`,
   and `-`): the launcher already reads files for others, and S has it. This is the largest single gap: 148 of the differences.
2. `cat -u`; `tail -r`; `tsort -w`; `cmp -l`; `uniq -f -s`; `cut -n`; `join -a 2 -1 -2 -e -o`; `paste` with 1 or many files; tab lists for `expand unexpand`;
   `strings -t`; `od -j -N`; `sort -n -c -C -m -b -f -d -i -t -k`; `printf` widths and `%b %o %u %x %X`, output before a bad argument;
   `expr` with more operators and `:` (the patterns exist); `tr [=c=] [x*n]`; `sed a c i y { } n N h g G H x : b t` (in `sed2`, unproved);
   `grep -f`, `sed -f`, `awk -f` (they only read a file); `diff -c -e -b`.

## (c) Big, or needs the system
1. Writing files from T tools (`tee`, `uniq out`, `sort -o`, `patch`, `uudecode`, `dd of=`, `sed w`).
2. Streaming and no size limit (`tail -f`, pipes that do not end).
3. The file system and processes: 83 utilities of the table (SYSTEM.md).
4. `sh` itself: redirections, `while`, functions, parameter expansion; on purpose much is refused.
5. Locales. awk with fractions (**P**). Back-references in grep.
