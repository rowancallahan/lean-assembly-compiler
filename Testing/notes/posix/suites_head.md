# The test suites of toybox and busybox against our tools

    apt-get install ncal sharutils xxd
    Testing/programs/cli/build.sh OUT
    Testing/notes/posix/suites.py OUT WORK --write     # WORK outside the repository; makes this file

Tools of commit COMMIT. toybox 887dc6590e76 (0BSD), busybox 371fe9f71d44 (GPL-2.0): the runner fetches both; none of their files is here.
Every case runs three times: ours, this machine's (Ubuntu 24.04), the suite's own (built from the same commit). All with `LC_ALL=C` and `USER=root`, without `POSIXLY_CORRECT`.
"right" is the suite's own verdict: toybox compares stdout, busybox stdout or, for the one-file cases, the exit status. A case that passes can still differ from POSIX; no suite looks at it.

* The other columns sort the cases where ours fails, by the **first** thing in the way: (a) our mistake by the POSIX text, (b) their extension, or something POSIX leaves open, (c) the case against the text, (d) needs the operating system (files, processes, clock, pipes). One case can hide a second mistake behind the first.
* "of them new": check.py did not have it. Each of those now has a case of its own wording in check.py.
* Changed against the suites' own way of running: the tool under test is the only one that is replaced in `PATH`; the switch to a UTF-8 locale in some toybox files is turned off; cases for a busybox built with or without a feature all run; their `diff` as a judge is `/usr/bin/diff`.
* "skipped": by a condition in the file. "tool not run": the case passed or failed without our program being started (shell builtin or a condition).
* Not run at all: `awk.tests:240` and `:281` (`false &&` in the file), `cal.tests:27` (only for a build with Unicode). Why each case is where it is: [suites_sorted.txt](suites_sorted.txt).

## Planted mistakes
Tools built from a changed copy of the source, then the runner run as usual:
* `tail` with 9 lines as the default: seen, 1 case (`toybox/tail.test:10`).
* `comm` with a blank for the first tab: seen, 10 cases (8 of busybox, 2 of toybox).
* `comm` with `-1` and `-2` swapped: **not seen**. Neither suite gives `comm` these options (`check.py` does).
