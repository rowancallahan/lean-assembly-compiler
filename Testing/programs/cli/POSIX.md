# The utilities of POSIX.1-2024 and nano

**155 utilities:** 40 done, 1 can be done now, 16 a useful part can be done, 83 needs something nano lacks, 15 too big. 79 of them are also in BusyBox.

Where the list comes from: the names of POSIX.1-2017 from Ubuntu's package `manpages-posix` 2017a; the site of the 2024 edition could not be reached (2026-12-28).
The differences to 2024 are **from memory**: removed `fort77` and the eleven batch tools `qalter` .. `qsub`; `c99` became `c17`; added `gettext`, `msgfmt`, `ngettext`, `xgettext`, `readlink`, `realpath`, `timeout`.
Not counted: the 15 special commands inside the shell (`break`, `:`, `.`, `eval`, `exec`, `exit`, `export`, ..). The BB column: BusyBox 1.36.1 as Ubuntu builds it has it (names only, no code was read).
Done means: compiled by nano, fuzzed against the real tool, with a theorem; which options and what is proved is in README.md.

## Done (40)

| utility | BB | note |
|---|---|---|
| `asa` |  | stdin: carriage control characters to newlines and form feeds |
| `basename` | yes | name and suffix |
| `cal` | yes | one month of one year; no "today" (needs the time) |
| `cat` | yes | stdin or files |
| `cksum` |  | CRC of the input and its length |
| `cmp` | yes | two files, -s |
| `comm` |  | two sorted files, -1 -2 -3 |
| `cut` | yes | -b -c -f -d -s |
| `dd` | yes | bs= skip= count= conv=lcase,ucase, from stdin |
| `dirname` | yes | one name |
| `echo` | yes | no options |
| `expand` | yes | -t |
| `expr` | yes | one operator: numbers and comparison; no `:` and no nesting |
| `false` | yes | always status 1 |
| `fold` | yes | -w, -s, -b |
| `gettext` |  | as without a catalogue |
| `grep` | yes | plain words (-F), -v -c -i -x -n -q; patterns are a larger piece |
| `head` | yes | -n, -c |
| `iconv` |  | LATIN1 to UTF-8 only |
| `join` |  | on the first field, -t, -a 1, -v |
| `more` | yes | not to a terminal: copies, with the names of the files |
| `ngettext` |  | as without a catalogue |
| `nl` | yes | one section; no patterns |
| `od` | yes | -A -t -b -c -v, one format at a time |
| `paste` | yes | -d -s, two files |
| `pathchk` |  | -p: checks the characters and lengths only |
| `printf` | yes | %s %d %i %c %%, escapes; no widths |
| `sed` | yes | one command d, p or s with plain words, line numbers in front; no patterns |
| `sort` | yes | whole lines, -r -u |
| `strings` | yes | -n |
| `tail` | yes | -n, -c, also from the start (`+`); no -f |
| `tee` | yes | stdout only: it can't write the files |
| `test` | yes | strings and numbers, up to 4 arguments; the file tests need files |
| `tr` | yes | sets, ranges, classes, -d -s -c |
| `true` | yes | always status 0 |
| `unexpand` | yes | -a -t |
| `uniq` | yes | -c -d -u |
| `uudecode` | yes | to stdout; theorem partial |
| `uuencode` | yes | stdin, name and mode as arguments |
| `wc` | yes | -l -w -c -m |

## Can be done now, not started (1)

| utility | BB | note |
|---|---|---|
| `tsort` |  | not done: several orders are right, so equal bytes is not the right statement |

## A useful part can be done, not started (16)

| utility | BB | note |
|---|---|---|
| `ar` | yes | listing an archive (-t, -p); writing one needs files |
| `compress` |  | the coder alone (LZW), stdin to stdout; no file replaced |
| `csplit` |  | cutting works, but it writes many files |
| `diff` | yes | the comparison of two files; memory for long inputs |
| `file` |  | kind from the first bytes; needs a file and its metadata too |
| `gencat` |  | reads text, writes a binary catalogue file |
| `getopts` |  | the parsing is bytes in, bytes out; as a tool it sets shell variables |
| `msgfmt` |  | text in, binary out |
| `nm` |  | the same: reads an object file |
| `patch` | yes | on stdin plus one file, result to stdout |
| `pr` |  | without the date in the header |
| `split` |  | cutting works, but it writes many files |
| `strip` |  | bytes in, bytes out on an object file; the format is work |
| `uncompress` | yes | the decoder alone, stdin to stdout |
| `what` |  | search for `@(#)` in the input |
| `zcat` | yes | the same decoder |

## Needs something nano lacks (83)

| utility | BB | note |
|---|---|---|
| `admin` |  | SCCS: writes history files |
| `alias` |  | state of the shell |
| `at` |  | processes, the time |
| `batch` |  | processes, the time |
| `bg` |  | state of the shell |
| `cd` |  | state of the shell |
| `chgrp` | yes | file properties |
| `chmod` | yes | file properties |
| `chown` | yes | file properties |
| `command` |  | state of the shell, processes |
| `cp` | yes | writing files |
| `crontab` | yes | processes, the time |
| `date` | yes | the time |
| `delta` |  | SCCS: writes history files |
| `df` | yes | file system information |
| `du` | yes | directories |
| `env` | yes | the environment, processes |
| `fc` |  | state of the shell |
| `fg` |  | state of the shell |
| `find` | yes | directories |
| `fuser` |  | other processes |
| `get` |  | SCCS: writes files |
| `getconf` |  | the system's limits |
| `hash` |  | state of the shell |
| `id` | yes | users and groups |
| `ipcrm` |  | shared memory |
| `ipcs` |  | shared memory |
| `jobs` |  | state of the shell |
| `kill` | yes | signals |
| `link` | yes | links |
| `ln` | yes | links |
| `locale` |  | the environment, files |
| `localedef` |  | writing files |
| `logger` | yes | the system log |
| `logname` | yes | users |
| `lp` |  | a printer |
| `ls` | yes | a list of names and their properties: directories |
| `mailx` |  | mail, terminal |
| `man` |  | files, a formatter |
| `mesg` |  | terminal |
| `mkdir` | yes | directories |
| `mkfifo` | yes | creating files |
| `mv` | yes | renaming files |
| `newgrp` |  | users, processes |
| `nice` |  | processes |
| `nohup` |  | processes |
| `pax` |  | directories, writing files |
| `prs` |  | SCCS: reads history files |
| `ps` | yes | processes |
| `pwd` | yes | the current directory |
| `read` |  | state of the shell |
| `readlink` | yes | links |
| `realpath` | yes | links, the current directory |
| `renice` | yes | processes |
| `rm` | yes | removing files |
| `rmdel` |  | SCCS: writes history files |
| `rmdir` | yes | directories |
| `sact` |  | SCCS: files |
| `sccs` |  | SCCS: processes |
| `sleep` | yes | the time |
| `stty` | yes | terminal |
| `tabs` |  | terminal |
| `talk` |  | terminal, network |
| `time` | yes | processes, the time |
| `timeout` | yes | processes, the time |
| `touch` | yes | times, creating files |
| `tput` |  | terminal, a table of terminals |
| `tty` | yes | terminal |
| `type` |  | state of the shell |
| `ulimit` |  | state of the shell |
| `umask` |  | state of the shell |
| `unalias` |  | state of the shell |
| `uname` | yes | the system's name |
| `unget` |  | SCCS: files |
| `unlink` | yes | removing files |
| `uucp` |  | network, files |
| `uustat` |  | network, files |
| `uux` |  | network, processes |
| `val` |  | SCCS: history files |
| `wait` |  | processes |
| `who` | yes | users, files |
| `write` |  | terminal |
| `xargs` | yes | processes |

## Too big, ignored (15)

| utility | BB | note |
|---|---|---|
| `awk` | yes | a language |
| `bc` | yes | a language, numbers of any length |
| `c17` |  | a compiler |
| `cflow` |  | a C reader |
| `ctags` |  | a C reader |
| `cxref` |  | a C reader; only with much work |
| `ed` | yes | an editor |
| `ex` |  | an editor |
| `lex` |  | a compiler |
| `m4` |  | a language |
| `make` |  | a language, processes |
| `sh` | yes | a language, processes |
| `vi` | yes | an editor |
| `xgettext` |  | a C reader |
| `yacc` |  | a compiler |
