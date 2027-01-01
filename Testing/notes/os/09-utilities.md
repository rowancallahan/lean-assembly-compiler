# 9. Utilities

The 155 names of the POSIX.1-2024 utility index [R: via keep_round1_posix TOOLS.md, which has each one's state]. The grouping is a judgment from memory [M].

"Pure" here: reads its input and the files it is given, writes only to its output.

Order: A1, A2, B1, B2, C1 (with `sh`), C2, C3, C4, C5; A3 and B4 when somebody needs them.

## A. Pure: input and arguments to output (56)

| step | utilities |
|---|---|
| A1 first: filters and strings | true false echo printf test expr basename dirname cat head tail wc sort uniq cut tr paste join comm cmp grep sed od fold expand unexpand nl tsort cksum strings |
| A2 next: more text work | awk bc diff iconv dd pr asa gettext ngettext uuencode uudecode what |
| A3 last: compilers and formats (large, little system) | lex yacc m4 cflow cxref ctags xgettext msgfmt gencat nm strip compress uncompress zcat |

## B. Needs files (part 3) (46)

| step | utilities |
|---|---|
| B1 look | ls find du df file pathchk pwd readlink realpath more |
| B2 change | mkdir rmdir rm cp mv touch unlink tee split csplit patch pax ar |
| B3 links, modes, owners (only if LB has them) | ln link mkfifo chmod chown chgrp |
| B4 editors and large (part 4 for ed, ex, vi) | ed ex vi c17 make man localedef locale |
| B5 old version control (SCCS); do not build | admin delta get prs rmdel sact sccs unget val |

## C. Needs the system (53)

| step | utilities |
|---|---|
| C1 the shell and what lives inside it (parts 2, 4) | sh cd read getopts alias unalias command type hash umask ulimit wait jobs fg bg fc |
| C2 processes (part 2) | env xargs kill ps sleep time timeout nohup nice renice fuser |
| C3 names and time (parts 1, 8) | uname date cal getconf logname id who newgrp |
| C4 terminal (parts 2, 4) | tty stty tput tabs mesg write talk |
| C5 services (part 6) | at batch crontab logger |
| C6 inter-process memory, mail, printer, network; do not build | ipcrm ipcs mailx lp uucp uustat uux |

## Traps
* `cal` needs the date only without operands; `pr` prints a date in its header; `sort -o`, `uniq in out`, `sed w` write files; `awk` can start programs and open files. "Pure" holds for the rest of their use.
* Shell built-ins (`cd`, `umask`, `ulimit`, `read`, `jobs`) change the shell itself and cannot be separate programs.

## Smallest version to promise
"A pure tool's output and exit status are a function of its arguments and input." (The tools compiled by nano can carry this.)

## Owner decides
* Which groups are in the first specification (my view: A1, B1, B2, and a small `sh`).
