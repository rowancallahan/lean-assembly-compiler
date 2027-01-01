# The test suites of toybox and busybox against our tools

    apt-get install ncal sharutils xxd
    Testing/programs/cli/build.sh OUT
    Testing/notes/posix/suites.py OUT WORK --write     # WORK outside the repository; makes this file

Tools of commit 1421f69. toybox 887dc6590e76 (0BSD), busybox 371fe9f71d44 (GPL-2.0): the runner fetches both; none of their files is here.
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

| tool | suite | cases | right | a | of them new | b | c | d | skipped | tool not run | GNU right | own right |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| awk | toybox | 142 | 61 | 55 | 16 | 14 | 10 | 2 | 0 | 0 | 118 | 142 |
| awk | busybox | 78 | 38 | 8 | 6 | 30 | 0 | 2 | 0 | 0 | 51 | 78 |
| basename | toybox | 12 | 9 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 12 | 12 |
| basename | busybox | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 2 |
| cal | busybox | 1 | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| cat | toybox | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 9 | 9 |
| cat | busybox | 6 | 2 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 6 | 6 |
| cksum | toybox | 9 | 5 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 5 | 9 |
| cmp | toybox | 16 | 9 | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 16 | 16 |
| cmp | busybox | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 1 |
| comm | toybox | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 | 3 |
| comm | busybox | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 8 | 8 |
| cut | toybox | 28 | 20 | 0 | 0 | 5 | 3 | 0 | 0 | 0 | 22 | 28 |
| cut | busybox | 28 | 26 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 27 | 28 |
| dd | toybox | 66 | 12 | 12 | 0 | 29 | 0 | 13 | 0 | 0 | 59 | 66 |
| dd | busybox | 6 | 2 | 1 | 0 | 1 | 0 | 2 | 0 | 0 | 6 | 6 |
| diff | toybox | 19 | 5 | 0 | 0 | 14 | 0 | 0 | 0 | 0 | 19 | 19 |
| diff | busybox | 18 | 4 | 3 | 0 | 6 | 0 | 5 | 0 | 0 | 13 | 18 |
| dirname | toybox | 5 | 4 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 5 | 5 |
| dirname | busybox | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 7 | 7 |
| echo | toybox | 24 | 6 | 0 | 0 | 18 | 0 | 0 | 0 | 0 | 23 | 24 |
| echo | busybox | 11 | 5 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 11 | 11 |
| expand | toybox | 10 | 8 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 10 | 10 |
| expand | busybox | 2 | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 1 | 2 |
| expr | toybox | 44 | 38 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 44 | 44 |
| expr | busybox | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 2 |
| false | busybox | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 2 |
| fold | toybox | 19 | 15 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 15 | 19 |
| fold | busybox | 4 | 3 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 3 | 4 |
| grep | toybox | 116 | 80 | 2 | 1 | 34 | 0 | 0 | 0 | 0 | 115 | 116 |
| grep | busybox | 51 | 39 | 3 | 0 | 9 | 0 | 0 | 0 | 0 | 48 | 48 |
| head | toybox | 15 | 7 | 0 | 0 | 7 | 0 | 1 | 0 | 0 | 15 | 15 |
| head | busybox | 3 | 2 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 3 | 3 |
| iconv | toybox | 5 | 0 | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 5 |
| more | toybox | 2 | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 2 | 2 |
| nl | toybox | 15 | 9 | 2 | 2 | 2 | 2 | 0 | 0 | 0 | 14 | 15 |
| nl | busybox | 3 | 1 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 3 | 3 |
| od | busybox | 25 | 7 | 0 | 0 | 18 | 0 | 0 | 0 | 0 | 21 | 22 |
| paste | toybox | 9 | 7 | 0 | 0 | 1 | 1 | 0 | 0 | 0 | 8 | 9 |
| paste | busybox | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 5 |
| patch | toybox | 13 | 1 | 0 | 0 | 2 | 0 | 10 | 0 | 0 | 13 | 13 |
| patch | busybox | 11 | 0 | 0 | 0 | 1 | 0 | 10 | 0 | 0 | 6 | 11 |
| printf | toybox | 47 | 36 | 0 | 0 | 11 | 0 | 0 | 0 | 0 | 47 | 47 |
| printf | busybox | 24 | 10 | 0 | 0 | 13 | 1 | 0 | 0 | 0 | 20 | 24 |
| sed | toybox | 111 | 56 | 17 | 15 | 36 | 0 | 1 | 1 | 0 | 105 | 110 |
| sed | busybox | 96 | 47 | 12 | 11 | 32 | 2 | 3 | 0 | 0 | 93 | 93 |
| sort | toybox | 32 | 22 | 0 | 0 | 10 | 0 | 0 | 0 | 0 | 26 | 32 |
| sort | busybox | 25 | 19 | 0 | 0 | 5 | 0 | 1 | 0 | 0 | 25 | 25 |
| strings | toybox | 13 | 9 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 13 | 13 |
| strings | busybox | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 | 1 |
| tail | toybox | 26 | 20 | 0 | 0 | 4 | 0 | 2 | 0 | 0 | 26 | 26 |
| tail | busybox | 4 | 3 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 4 | 4 |
| tee | toybox | 3 | 2 | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 3 | 3 |
| tee | busybox | 2 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 0 | 2 | 2 |
| test | toybox | 81 | 47 | 0 | 0 | 0 | 0 | 34 | 0 | 6 | 81 | 81 |
| test | busybox | 17 | 13 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 16 | 17 |
| tr | toybox | 6 | 4 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 5 | 6 |
| tr | busybox | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 10 | 10 |
| true | busybox | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 2 |
| tsort | toybox | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 | 4 |
| tsort | busybox | 20 | 20 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 20 | 20 |
| unexpand | busybox | 24 | 14 | 0 | 0 | 8 | 2 | 0 | 0 | 0 | 17 | 24 |
| uniq | busybox | 14 | 9 | 0 | 0 | 3 | 0 | 2 | 0 | 0 | 14 | 14 |
| uudecode | toybox | 9 | 0 | 8 | 8 | 0 | 0 | 1 | 0 | 0 | 9 | 9 |
| uuencode | toybox | 9 | 1 | 0 | 0 | 0 | 4 | 4 | 0 | 0 | 1 | 9 |
| uuencode | busybox | 19 | 18 | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 19 | 19 |
| wc | toybox | 25 | 10 | 0 | 0 | 12 | 3 | 0 | 0 | 0 | 21 | 25 |
| wc | busybox | 5 | 4 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 5 | 5 |
| total |  | 1484 | 846 | 131 | 59 | 367 | 42 | 97 | 1 | 6 | 1342 | 1474 |

## The files counted
Calls of a testing function in the text, against cases that ran (a loop gives more than one):

| suite | file | calls | cases |
|---|---|---|---|
| toybox | awk.test | 142 | 142 |
| toybox | basename.test | 12 | 12 |
| toybox | cat.test | 9 | 9 |
| toybox | cksum.test | 9 | 9 |
| toybox | cmp.test | 16 | 16 |
| toybox | comm.test | 3 | 3 |
| toybox | cut.test | 28 | 28 |
| toybox | dd.test | 66 | 66 |
| toybox | diff.test | 19 | 19 |
| toybox | dirname.test | 5 | 5 |
| toybox | echo.test | 24 | 24 |
| toybox | expand.test | 10 | 10 |
| toybox | expr.test | 44 | 44 |
| toybox | fold.test | 19 | 19 |
| toybox | grep.test | 116 | 116 |
| toybox | head.test | 15 | 15 |
| toybox | iconv.test | 5 | 5 |
| toybox | more.test | 2 | 2 |
| toybox | nl.test | 15 | 15 |
| toybox | paste.test | 9 | 9 |
| toybox | patch.test | 13 | 13 |
| toybox | printf.test | 47 | 47 |
| toybox | sed.test | 110 | 111 |
| toybox | sort.test | 32 | 32 |
| toybox | strings.test | 13 | 13 |
| toybox | tail.test | 26 | 26 |
| toybox | tee.test | 3 | 3 |
| toybox | test.test | 61 | 81 |
| toybox | tr.test | 6 | 6 |
| toybox | tsort.test | 4 | 4 |
| toybox | uudecode.test | 9 | 9 |
| toybox | uuencode.test | 9 | 9 |
| toybox | wc.test | 21 | 25 |
| busybox | awk.tests | 80 | 78 |
| busybox | basename/ | 2 | 2 |
| busybox | cal.tests | 2 | 1 |
| busybox | cat.tests | 4 | 4 |
| busybox | cat/ | 2 | 2 |
| busybox | cmp/ | 1 | 1 |
| busybox | comm.tests | 8 | 8 |
| busybox | cut.tests | 23 | 23 |
| busybox | cut/ | 5 | 5 |
| busybox | dd/ | 6 | 6 |
| busybox | diff.tests | 18 | 18 |
| busybox | dirname/ | 7 | 7 |
| busybox | echo/ | 11 | 11 |
| busybox | expand.tests | 2 | 2 |
| busybox | expr/ | 2 | 2 |
| busybox | false/ | 2 | 2 |
| busybox | fold.tests | 4 | 4 |
| busybox | grep.tests | 51 | 51 |
| busybox | head.tests | 3 | 3 |
| busybox | nl.tests | 3 | 3 |
| busybox | od.tests | 25 | 25 |
| busybox | paste/ | 5 | 5 |
| busybox | patch.tests | 11 | 11 |
| busybox | printf.tests | 24 | 24 |
| busybox | sed.tests | 96 | 96 |
| busybox | sort.tests | 25 | 25 |
| busybox | strings/ | 1 | 1 |
| busybox | tail.tests | 2 | 2 |
| busybox | tail/ | 2 | 2 |
| busybox | tee/ | 2 | 2 |
| busybox | test.tests | 17 | 17 |
| busybox | tr.tests | 5 | 5 |
| busybox | tr/ | 5 | 5 |
| busybox | true/ | 2 | 2 |
| busybox | tsort.tests | 20 | 20 |
| busybox | unexpand.tests | 10 | 24 |
| busybox | uniq.tests | 14 | 14 |
| busybox | uuencode.tests | 19 | 19 |
| busybox | wc/ | 5 | 5 |

## (a) our mistake, not in check.py before

- awk: no %f in printf; numbers are to be floating point: "All arithmetic shall follow the semantics of floating-point arithmetic" — busybox/awk.tests:114
- awk: no functions of one's own: "The awk language also provides user-defined functions." — busybox/awk.tests:138, busybox/awk.tests:164, busybox/awk.tests:43, busybox/awk.tests:53, busybox/awk.tests:68
- sed: a\ i\ c\ whose text comes in the next -e is refused: "Add the editing commands specified by the script option-argument to the end of the script of editing commands." — busybox/sed.tests:105, busybox/sed.tests:46, toybox/sed.test:124, toybox/sed.test:129, toybox/sed.test:66, toybox/sed.test:77, toybox/sed.test:79
- sed: a letter, blank, digit or + as delimiter is refused: "c is any character other than <backslash> or <newline>" ("\cREc"; for s the same, "the escaped delimiter shall be treated as that literal character") — busybox/sed.tests:315, busybox/sed.tests:328, busybox/sed.tests:338, busybox/sed.tests:57, toybox/sed.test:41, toybox/sed.test:42, toybox/sed.test:44, toybox/sed.test:56
- sed: no empty RE: "If an RE is empty (that is, no pattern is specified) sed shall behave as if the last RE used in the last command applied" — busybox/sed.tests:411, toybox/sed.test:115
- sed: no n, N, P, D: "If no next line of input is available, the N command verb shall branch to the end of the script" — busybox/sed.tests:76, busybox/sed.tests:81, busybox/sed.tests:87, busybox/sed.tests:94
- awk: no RS: "The first character of the string value of RS shall be the input record separator" ; "If RS is null, then records are separated by sequences consisting of a <newline> plus one or more blank lines" — toybox/awk.test:212, toybox/awk.test:217, toybox/awk.test:438, toybox/awk.test:439, toybox/awk.test:440, toybox/awk.test:441
- awk: no getline: "getline function (see Input/Output and General Functions)" is part of the language — toybox/awk.test:275, toybox/awk.test:452
- awk: a program of BEGIN only stops on a file operand that is not there: "awk shall exit without reading its input when the last statement in the last BEGIN action is executed." — toybox/awk.test:308
- awk: no sqrt: "Return the square root of x." — toybox/awk.test:320
- awk: no srand: "Set the seed value for rand to expr or use the seconds since the Epoch if expr is omitted." — toybox/awk.test:431
- awk: no nextfile: "The nextfile statement shall cause all further processing of the current input file to be abandoned." — toybox/awk.test:450
- awk: no atan2: "Return arctangent of y/x in radians" — toybox/awk.test:465
- awk: no ARGC and ARGV: "ARGC shall be initialized to the number of elements in the ARGV array." — toybox/awk.test:492, toybox/awk.test:493, toybox/awk.test:494
- grep: a back-reference is refused: "The back-reference expression '\n' shall match the same (possibly empty) string of characters as was matched by a subexpression" — toybox/grep.test:121
- nl: no -b pSTRING: "Number only lines that contain the basic regular expression specified in string." — toybox/nl.test:38
- nl: a negative -v is refused: "Specify the initial value used to number logical page lines." (no bound given) — toybox/nl.test:44
- sed: no n: "replace the pattern space with the next line of input" — toybox/sed.test:143
- sed: no l (nor N): "Write the pattern space to standard output in a visually unambiguous form." — toybox/sed.test:196, toybox/sed.test:197, toybox/sed.test:203, toybox/sed.test:208
- uudecode: no -o: "Specifying an outfile option-argument of - or /dev/stdout shall indicate standard output." — toybox/uudecode.test:11, toybox/uudecode.test:13, toybox/uudecode.test:16, toybox/uudecode.test:18, toybox/uudecode.test:20, toybox/uudecode.test:22, toybox/uudecode.test:7, toybox/uudecode.test:9

## (a) our mistake, check.py or the README had it

- awk: no -f: "Specify the pathname of the file progfile containing an awk program." (these pass when the program is given as an argument) — busybox/awk.tests:373, toybox/awk.test:159, toybox/awk.test:164, toybox/awk.test:169, toybox/awk.test:182, toybox/awk.test:188, toybox/awk.test:192, toybox/awk.test:196, toybox/awk.test:200, toybox/awk.test:206, toybox/awk.test:209, toybox/awk.test:221, toybox/awk.test:224, toybox/awk.test:228, toybox/awk.test:236, toybox/awk.test:239, toybox/awk.test:243, toybox/awk.test:247, toybox/awk.test:250, toybox/awk.test:255, toybox/awk.test:279, toybox/awk.test:283, toybox/awk.test:291, toybox/awk.test:294, toybox/awk.test:300, toybox/awk.test:312, toybox/awk.test:316, toybox/awk.test:325, toybox/awk.test:331, toybox/awk.test:334, toybox/awk.test:337, toybox/awk.test:340, toybox/awk.test:345, toybox/awk.test:358, toybox/awk.test:361, toybox/awk.test:366, toybox/awk.test:403, toybox/awk.test:410
- awk: whole numbers only: "All arithmetic shall follow the semantics of floating-point arithmetic" — busybox/awk.tests:484, toybox/awk.test:270, toybox/awk.test:349
- dd: no if=: "Specify the input pathname; the default is standard input." — busybox/dd/dd-accepts-if, toybox/dd.test:100, toybox/dd.test:17, toybox/dd.test:20, toybox/dd.test:24, toybox/dd.test:48, toybox/dd.test:69, toybox/dd.test:73, toybox/dd.test:77, toybox/dd.test:80, toybox/dd.test:83, toybox/dd.test:88, toybox/dd.test:92
- diff: no -b: "Cause any amount of white space at the end of a line to be treated as a single <newline>" — busybox/diff.tests:113, busybox/diff.tests:69, busybox/diff.tests:75
- grep: no -f: "Read one or more patterns from the file named by the pathname pattern_file." — busybox/grep.tests:134, busybox/grep.tests:140, busybox/grep.tests:82, toybox/grep.test:234
- sed: no -f: "Add the editing commands in the file script_file to the end of the script of editing commands." — busybox/sed.tests:117, toybox/sed.test:125, toybox/sed.test:126
- expand: -t above 4096 is refused: "argument tablist consists of either a single positive decimal integer or a list" (no bound) — toybox/expand.test:25, toybox/expand.test:26
- expr: no ":": "The ':' matching operator shall compare the string resulting from the evaluation of expr1 with the regular expression pattern" — toybox/expr.test:29, toybox/expr.test:30, toybox/expr.test:31, toybox/expr.test:32, toybox/expr.test:35, toybox/expr.test:51

## (b) their extension, or left open by POSIX

- awk: gawk's bit functions and gensub — busybox/awk.tests:104, busybox/awk.tests:105, busybox/awk.tests:106, busybox/awk.tests:28, busybox/awk.tests:565, busybox/awk.tests:570, busybox/awk.tests:578, busybox/awk.tests:583, busybox/awk.tests:588, busybox/awk.tests:593, busybox/awk.tests:598, toybox/awk.test:454, toybox/awk.test:455, toybox/awk.test:456, toybox/awk.test:457, toybox/awk.test:458, toybox/awk.test:459, toybox/awk.test:460, toybox/awk.test:461
- awk: func, -e, -b, \x and \u, ERRNO: not in POSIX — busybox/awk.tests:126, busybox/awk.tests:174, busybox/awk.tests:380, busybox/awk.tests:97, toybox/awk.test:481, toybox/awk.test:490
- awk: POSIX leaves it open: empty RE in split, RS of more than one character, empty FS, the first seed, \< , a bad ERE, backslash-newline in a string — busybox/awk.tests:133, busybox/awk.tests:477, busybox/awk.tests:615, toybox/awk.test:429, toybox/awk.test:432, toybox/awk.test:437, toybox/awk.test:445
- awk: the case wants the wording of their own message — busybox/awk.tests:316, busybox/awk.tests:319, busybox/awk.tests:322, busybox/awk.tests:325, busybox/awk.tests:328, busybox/awk.tests:387, busybox/awk.tests:392, busybox/awk.tests:399, busybox/awk.tests:404, busybox/awk.tests:409, busybox/awk.tests:427, busybox/awk.tests:80
- cat -e -v -n -b (POSIX has -u only) — busybox/cat.tests:10, busybox/cat.tests:18, busybox/cat.tests:26, busybox/cat.tests:38
- cut -n with -f (POSIX has -n with -b only) — busybox/cut.tests:66, toybox/cut.test:78
- cut -D -F — busybox/cut.tests:70
- dd: iflag=, oflag=, status=, conv=fsync/sparse/nocreat, count with a blank or 0x — busybox/dd/dd-count-bytes, toybox/dd.test:105, toybox/dd.test:106, toybox/dd.test:109, toybox/dd.test:111, toybox/dd.test:121, toybox/dd.test:123, toybox/dd.test:125, toybox/dd.test:136, toybox/dd.test:139, toybox/dd.test:144, toybox/dd.test:151, toybox/dd.test:154, toybox/dd.test:159, toybox/dd.test:163, toybox/dd.test:168, toybox/dd.test:174, toybox/dd.test:18, toybox/dd.test:180, toybox/dd.test:19, toybox/dd.test:206, toybox/dd.test:213, toybox/dd.test:220, toybox/dd.test:225, toybox/dd.test:230, toybox/dd.test:234, toybox/dd.test:60, toybox/dd.test:63, toybox/dd.test:95, toybox/dd.test:96
- diff -B and -N — busybox/diff.tests:101, busybox/diff.tests:107, busybox/diff.tests:198, busybox/diff.tests:81, busybox/diff.tests:87
- diff - -: "If both file1 and file2 refer to standard input ... the results are undefined." — busybox/diff.tests:41, toybox/diff.test:11
- echo: options and backslashes: "If the first operand consists of a '-' followed by one or more characters from the set {'e', 'E', 'n'} ... the results are implementation-defined." — busybox/echo/echo-does-not-print-newline, busybox/echo/echo-prints-slash-zero, busybox/echo/echo-prints-slash_00041, busybox/echo/echo-prints-slash_0041, busybox/echo/echo-prints-slash_041, busybox/echo/echo-prints-slash_41, toybox/echo.test:16, toybox/echo.test:17, toybox/echo.test:19, toybox/echo.test:21, toybox/echo.test:22, toybox/echo.test:24, toybox/echo.test:28, toybox/echo.test:31, toybox/echo.test:32, toybox/echo.test:33, toybox/echo.test:36, toybox/echo.test:39, toybox/echo.test:40, toybox/echo.test:41, toybox/echo.test:44, toybox/echo.test:45, toybox/echo.test:48, toybox/echo.test:51
- grep -r -R -o -b -L -A -B -C -a -z -Z -m --color --exclude-dir — busybox/grep.tests:100, busybox/grep.tests:102, busybox/grep.tests:104, busybox/grep.tests:113, busybox/grep.tests:119, busybox/grep.tests:217, busybox/grep.tests:227, busybox/grep.tests:66, busybox/grep.tests:67, toybox/grep.test:114, toybox/grep.test:123, toybox/grep.test:125, toybox/grep.test:127, toybox/grep.test:129, toybox/grep.test:134, toybox/grep.test:153, toybox/grep.test:156, toybox/grep.test:160, toybox/grep.test:162, toybox/grep.test:171, toybox/grep.test:172, toybox/grep.test:181, toybox/grep.test:189, toybox/grep.test:199, toybox/grep.test:219, toybox/grep.test:22, toybox/grep.test:221, toybox/grep.test:222, toybox/grep.test:228, toybox/grep.test:230, toybox/grep.test:246, toybox/grep.test:248, toybox/grep.test:254, toybox/grep.test:46, toybox/grep.test:52, toybox/grep.test:74, toybox/grep.test:75, toybox/grep.test:77, toybox/grep.test:78, toybox/grep.test:80, toybox/grep.test:89, toybox/grep.test:90, toybox/grep.test:91
- head: -N, -v, -q, -c with -n (synopsis "[-c number|-n number]"), a negative count, an option after an operand — busybox/head.tests:35, toybox/head.test:10, toybox/head.test:15, toybox/head.test:16, toybox/head.test:27, toybox/head.test:33, toybox/head.test:34, toybox/head.test:9
- od -a -B -D -e -F -f -H -X -h -i -O -I -L -l --traditional (XSI has -bcdosx) — busybox/od.tests:112, busybox/od.tests:123, busybox/od.tests:134, busybox/od.tests:144, busybox/od.tests:154, busybox/od.tests:164, busybox/od.tests:174, busybox/od.tests:194, busybox/od.tests:204, busybox/od.tests:216, busybox/od.tests:223, busybox/od.tests:230, busybox/od.tests:250, busybox/od.tests:26, busybox/od.tests:260, busybox/od.tests:270, busybox/od.tests:46, busybox/od.tests:64
- patch --dry-run, a second operand — busybox/patch.tests:156, toybox/patch.test:100, toybox/patch.test:7
- printf %f %g: "The a, A, e, E, f, F, g, and G conversion specifiers need not be supported." — busybox/printf.tests:111, busybox/printf.tests:42, busybox/printf.tests:47, busybox/printf.tests:52, busybox/printf.tests:57, busybox/printf.tests:62, toybox/printf.test:52, toybox/printf.test:60
- printf: the case wants the wording of their own messages — busybox/printf.tests:128, busybox/printf.tests:136, busybox/printf.tests:141
- printf: length modifiers and * (not in the format notation of POSIX) — busybox/printf.tests:146, busybox/printf.tests:67, busybox/printf.tests:72, busybox/printf.tests:77
- sed: one-line a, i, c, or their text on the command's line (POSIX: a\ and a newline) — busybox/sed.tests:134, busybox/sed.tests:136, busybox/sed.tests:140, busybox/sed.tests:155, busybox/sed.tests:254, busybox/sed.tests:264, busybox/sed.tests:276, busybox/sed.tests:285, busybox/sed.tests:42, busybox/sed.tests:90, toybox/sed.test:108, toybox/sed.test:112, toybox/sed.test:119, toybox/sed.test:139, toybox/sed.test:154, toybox/sed.test:67, toybox/sed.test:73, toybox/sed.test:75, toybox/sed.test:81, toybox/sed.test:82
- sed -i -s -z --version, T, addr,+N, flags i and x, \0 — busybox/sed.tests:138, busybox/sed.tests:182, busybox/sed.tests:189, busybox/sed.tests:200, busybox/sed.tests:203, busybox/sed.tests:249, busybox/sed.tests:299, busybox/sed.tests:307, busybox/sed.tests:373, busybox/sed.tests:379, busybox/sed.tests:385, busybox/sed.tests:392, busybox/sed.tests:399, toybox/sed.test:104, toybox/sed.test:144, toybox/sed.test:146, toybox/sed.test:148, toybox/sed.test:152, toybox/sed.test:161, toybox/sed.test:162, toybox/sed.test:163, toybox/sed.test:164, toybox/sed.test:165, toybox/sed.test:166, toybox/sed.test:167, toybox/sed.test:168, toybox/sed.test:169, toybox/sed.test:181, toybox/sed.test:194, toybox/sed.test:198, toybox/sed.test:199
- sed: a last line without newline (an input file that is no text file: left open) — busybox/sed.tests:152, toybox/sed.test:151, toybox/sed.test:35
- sed: ; after a label: "Editing commands other than a, b, c, i, r, t, w, :, and # can be followed by a <semicolon>" — busybox/sed.tests:225, busybox/sed.tests:342, busybox/sed.tests:64, busybox/sed.tests:65, busybox/sed.tests:69, busybox/sed.tests:71, busybox/sed.tests:73, busybox/sed.tests:84, toybox/sed.test:158, toybox/sed.test:70, toybox/sed.test:71, toybox/sed.test:72
- sort -x -g -h -M -s -z, negative keys, x in a key, an option after an operand — busybox/sort.tests:160, busybox/sort.tests:178, busybox/sort.tests:191, busybox/sort.tests:222, busybox/sort.tests:233, toybox/sort.test:100, toybox/sort.test:112, toybox/sort.test:114, toybox/sort.test:119, toybox/sort.test:121, toybox/sort.test:127, toybox/sort.test:17, toybox/sort.test:18, toybox/sort.test:91
- strings -f -o — busybox/strings/strings-works-like-GNU, toybox/strings.test:14, toybox/strings.test:15, toybox/strings.test:17, toybox/strings.test:19
- tail -N, -c with -n ("[-c number|-n number]"), -F with -s — busybox/tail/tail-works, toybox/tail.test:23, toybox/tail.test:57, toybox/tail.test:59, toybox/tail.test:77
- test: -a, -o and more than 4 arguments: ">4 arguments: The results are unspecified." — busybox/test.tests:59, busybox/test.tests:64, busybox/test.tests:69, busybox/test.tests:74
- unexpand -f, --first-only — busybox/unexpand.tests:36.12, busybox/unexpand.tests:36.13, busybox/unexpand.tests:36.14, busybox/unexpand.tests:36.15, busybox/unexpand.tests:36.2, busybox/unexpand.tests:36.3, busybox/unexpand.tests:36.4, busybox/unexpand.tests:36.5
- uniq -w; uniq input - — busybox/uniq.tests:35, busybox/uniq.tests:64, busybox/uniq.tests:72
- wc -L, -c together with -m ("[-c|-m]") — busybox/wc/wc-prints-longest-line-length, toybox/wc.test:24, toybox/wc.test:40, toybox/wc.test:41, toybox/wc.test:42, toybox/wc.test:43, toybox/wc.test:44, toybox/wc.test:45, toybox/wc.test:46, toybox/wc.test:47, toybox/wc.test:48, toybox/wc.test:49, toybox/wc.test:52
- basename -a and -s — toybox/basename.test:16, toybox/basename.test:17, toybox/basename.test:18
- cksum -N -P -I — toybox/cksum.test:20, toybox/cksum.test:25, toybox/cksum.test:27, toybox/cksum.test:29
- cmp: words after "EOF on NAME" are optional: "The <additional info> field shall either be null or a string" — toybox/cmp.test:25, toybox/cmp.test:36, toybox/cmp.test:38
- cmp -s with a missing file: "It is unspecified whether a diagnostic message is written to standard error" — toybox/cmp.test:41
- cmp -n and offsets — toybox/cmp.test:47
- cmp with one operand — toybox/cmp.test:6, toybox/cmp.test:9
- cut -O, -C, -D, -F — toybox/cut.test:21, toybox/cut.test:36, toybox/cut.test:39, toybox/cut.test:48
- diff -L, --label, --strip-trailing-cr, line formats, --no-dereference, --show-function-line — toybox/diff.test:113, toybox/diff.test:13, toybox/diff.test:136, toybox/diff.test:28, toybox/diff.test:41, toybox/diff.test:46, toybox/diff.test:47, toybox/diff.test:51, toybox/diff.test:54, toybox/diff.test:61, toybox/diff.test:73, toybox/diff.test:81, toybox/diff.test:82
- dirname with two operands — toybox/dirname.test:11
- more on a directory — toybox/more.test:15
- nl -E, two file operands — toybox/nl.test:49, toybox/nl.test:55
- paste: an option after the operands — toybox/paste.test:17
- printf: \e, \x and other backslashes: "The interpretation of a <backslash> followed by any other sequence of characters is unspecified." — toybox/printf.test:17, toybox/printf.test:19, toybox/printf.test:26, toybox/printf.test:70, toybox/printf.test:80, toybox/printf.test:81, toybox/printf.test:86, toybox/printf.test:87, toybox/printf.test:89
- sed: POSIX leaves it open: [ as delimiter, other escapes in y — toybox/sed.test:131, toybox/sed.test:60
- sort -u: which of the lines with equal keys is kept is left open — toybox/sort.test:135
- tr -t — toybox/tr.test:10, toybox/tr.test:11

## (c) the case contradicts the text

- cal: one layout is wanted: "in an unspecified format" — busybox/cal.tests:10
- the case counts UTF-8 characters; in the C locale a character is a byte — busybox/expand.tests:18, busybox/fold.tests:35, toybox/awk.test:447, toybox/awk.test:448, toybox/awk.test:468, toybox/awk.test:469, toybox/awk.test:470, toybox/awk.test:472, toybox/awk.test:473, toybox/awk.test:479, toybox/awk.test:482, toybox/awk.test:487, toybox/cut.test:33, toybox/cut.test:81, toybox/fold.test:24, toybox/fold.test:26, toybox/fold.test:28, toybox/fold.test:29, toybox/iconv.test:14, toybox/iconv.test:15, toybox/iconv.test:16, toybox/iconv.test:17, toybox/iconv.test:18, toybox/paste.test:23, toybox/wc.test:32, toybox/wc.test:33, toybox/wc.test:35
- nl: blanks before a line without number: "<empty> When line numbers are suppressed for a portion of the page; the <separator> is also suppressed." — busybox/nl.tests:19, busybox/nl.tests:29, toybox/nl.test:34, toybox/nl.test:36
- printf '"x' with more characters: they want no message and status 0, but the argument is not completely converted — busybox/printf.tests:32
- sed 2,1p where line 2 never reaches the command: the range cannot begin — busybox/sed.tests:242, busybox/sed.tests:295
- unexpand without -a converts blanks that do not lead the line — busybox/unexpand.tests:28, busybox/unexpand.tests:69
- cut -d newline: fields are parts of a line: "Lines with no field delimiters shall be passed through intact" — toybox/cut.test:84
- uuencode: no line with ` before "end": "shall be followed by a line containing only a <space> or '`' character" — toybox/uuencode.test:11, toybox/uuencode.test:13, toybox/uuencode.test:15, toybox/uuencode.test:9

## (d) needs the operating system

- writes or looks at files (of=, -o, tee FILE, w, patch in place, > in awk) — busybox/awk.tests:461, busybox/dd/dd-accepts-of, busybox/dd/dd-prints-count-to-standard-error, busybox/patch.tests:103, busybox/patch.tests:132, busybox/patch.tests:179, busybox/patch.tests:216, busybox/patch.tests:230, busybox/patch.tests:245, busybox/patch.tests:31, busybox/patch.tests:53, busybox/patch.tests:75, busybox/patch.tests:9, busybox/sed.tests:158, busybox/sed.tests:405, busybox/sed.tests:425, busybox/sort.tests:169, busybox/tee/tee-appends-input, busybox/tee/tee-tees-input, busybox/uniq.tests:30, busybox/uniq.tests:32, toybox/awk.test:260, toybox/awk.test:353, toybox/dd.test:25, toybox/dd.test:26, toybox/dd.test:28, toybox/dd.test:31, toybox/dd.test:34, toybox/dd.test:36, toybox/dd.test:39, toybox/dd.test:43, toybox/dd.test:52, toybox/dd.test:56, toybox/dd.test:58, toybox/patch.test:108, toybox/patch.test:119, toybox/patch.test:15, toybox/patch.test:24, toybox/patch.test:34, toybox/patch.test:45, toybox/patch.test:55, toybox/patch.test:66, toybox/patch.test:78, toybox/patch.test:90, toybox/sed.test:191, toybox/tee.test:9, toybox/uudecode.test:25
- processes and pipes from awk — busybox/awk.tests:466
- diff of directories — busybox/diff.tests:135, busybox/diff.tests:149, busybox/diff.tests:165, busybox/diff.tests:182, busybox/diff.tests:220
- the mode of a file — busybox/uuencode.tests:17, toybox/uuencode.test:18, toybox/uuencode.test:20, toybox/uuencode.test:22, toybox/uuencode.test:24
- waits for more input, reads a pipe in pieces, or leaves the file offset for the next reader: "ensure that the file offset in the open file description is properly positioned just past the last byte processed" — toybox/dd.test:114, toybox/dd.test:130, toybox/head.test:35, toybox/tail.test:64, toybox/tail.test:72
- test about files and the terminal (-e -f -d -r -w -x -t -nt -ef ...) — toybox/test.test:120, toybox/test.test:121, toybox/test.test:123, toybox/test.test:125, toybox/test.test:128, toybox/test.test:131, toybox/test.test:14, toybox/test.test:40, toybox/test.test:41, toybox/test.test:42, toybox/test.test:43, toybox/test.test:44, toybox/test.test:45, toybox/test.test:46, toybox/test.test:48, toybox/test.test:49, toybox/test.test:55, toybox/test.test:56, toybox/test.test:67.2, toybox/test.test:67.3, toybox/test.test:69.2, toybox/test.test:69.3, toybox/test.test:77, toybox/test.test:77.2, toybox/test.test:77.3, toybox/test.test:87, toybox/test.test:87.2, toybox/test.test:87.3, toybox/test.test:87.4, toybox/test.test:87.5, toybox/test.test:87.6, toybox/test.test:87.7, toybox/test.test:87.8, toybox/test.test:87.9
