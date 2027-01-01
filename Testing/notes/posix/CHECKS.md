# Checks: our tools against this machine's

    Testing/programs/cli/build.sh OUT          # on keep_round1_tools (commit 2d3c6cb)
    Testing/notes/posix/check.py OUT           # from this branch

804 cases, `POSIXLY_CORRECT=1 LC_ALL=C`, real tools of Ubuntu 24.04 (coreutils, GNU grep/sed/diff/patch, mawk). 400 differ in exit
status or stdout; all are below, sorted by cause. The sorting is by hand-written rules, so read W first and do not trust the
other group borders line by line. The real tool is not the standard: where they differ, POSIX decides.

Not compared: asa (no real one here); long inputs; locales; signals; stderr wording. `ours is silent` is not in every line:
**almost every refusal of ours writes nothing to stderr** (XCU 1.4 requires a message, **R**), which is counted once here and not per case.

## What the differences show (R = read in POSIX.1-2024, M = memory)
1. **Unreadable stdin gives status 0 and an empty result** (`wc < dir`, `sort <&-`). `cli_x86.c`: `if (STDIN) n += fread(..)` never
   looks at `ferror(stdin)`; files are checked. The worst find: a wrong answer that says "success".
2. **One bad file ends everything** (launcher `die`): POSIX tools report it and go on with the rest (**R**, XCU 1.4).
   `grep -q` must exit 0 once a line is selected, whatever else fails (**R**, grep page).
3. **Silently wrong output:** `paste - -` (**R**: lines are taken in turn), `join -v 1 -v 2` (**M**: the page has `[-a n|-v n]` once; for `-a` both are allowed, **R**), `tr ab '[c*]'` (**R**),
   `od -t x2 -t c` (**R**: `-t` may be repeated).
4. **`--`** is not taken by `basename`, `dirname`, `expr`, `cksum`, `asa` (**R**, XCU 1.4 and XBD 12.2 guideline 10). `echo` must NOT take it (**R**).
5. `printf '%d' x`: we print nothing. POSIX: message, go on, write what there is, exit >0 (**R**).
6. `pathchk a` exits 1 (without `-p` we cannot look at the file system).
7. `true >&-` exits 2 (the launcher's `fclose` fails although nothing was to be written).

## Wrong against POSIX (or silently wrong) (48)

```
cat a nofile b                               # status ours 2, real 1; stdout ours b'', real b'b\na\nc\nb\nx\nc\n'  [one missing file: the others are not processed]
true >&-                                     # status ours 2, real 0  [true must exit 0]
grep -q a nofile a                           # status ours 2, real 0  [grep -q with a selected line must exit 0]
grep -q a a nofile                           # status ours 2, real 0  [grep -q with a selected line must exit 0]
grep a a nofile                              # stdout ours b'', real b'a:a\n'  [one missing file: the others are not processed]
grep -s a nofile a                           # stdout ours b'', real b'a:a\n'  [one missing file: the others are not processed]
grep -c a a nofile                           # stdout ours b'', real b'a:1\n'  [one missing file: the others are not processed]
grep -l a a nofile                           # stdout ours b'', real b'a\n'  [one missing file: the others are not processed]
grep a a -c                                  # stdout ours b'', real b'a:a\n'  [one missing file: the others are not processed]
sed p nofile a                               # stdout ours b'', real b'b\nb\na\na\nc\nc\n'  [one missing file: the others are not processed]
sed -n p a nofile                            # stdout ours b'', real b'b\na\nc\n'  [one missing file: the others are not processed]
join -v 1 -v 2 j1 j2                         # stdout ours b'3 d\n', real b'2 b\n3 d\n'  [only the last -v counts]
printf '1\n2\n' | paste - -                  # stdout ours b'1\t\n2\t\n', real b'1\t2\n'  [`- -` must take lines in turn]
printf ab | tr ab '[c*]'                     # stdout ours b'[c', real b'cc'  [[c*] in string2 read as plain bytes]
basename -- -x                               # stdout ours b'--\n', real b'-x\n'  [`--` not taken as end of options]
dirname -- -x/y                              # status ours 1, real 0; stdout ours b'', real b'-x\n'  [`--` not taken as end of options]
expr -- 1                                    # status ours 2, real 0; stdout ours b'', real b'1\n'  [`--` not taken as end of options]
printf '%d\n' x                              # stdout ours b'', real b'0\n'  [printf must still write the output, then exit >0]
printf '%d\n' 1x                             # stdout ours b'', real b'1\n'  [printf must still write the output, then exit >0]
printf 'ok %d' 1 z                           # stdout ours b'', real b'ok 1ok 0'  [printf must still write the output, then exit >0]
pathchk a                                    # status ours 1, real 0  [a good path name without -p gives status 1]
awk {print} a nofile                         # stdout ours b'', real b'b\na\nc\n'  [one missing file: the others are not processed]
cksum <d                                     # status ours 0, real 1; stdout ours b'4294967295 0\n', real b''  [unreadable stdin taken as empty, status 0]
cksum <&-                                    # status ours 0, real 1; stdout ours b'4294967295 0\n', real b''  [unreadable stdin taken as empty, status 0]
expand <d                                    # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
expand <&-                                   # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
fold <d                                      # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
fold <&-                                     # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
head <d                                      # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
head <&-                                     # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
nl <d                                        # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
nl <&-                                       # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
od <d                                        # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
od <&-                                       # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
sort <d                                      # status ours 0, real 2  [unreadable stdin taken as empty, status 0]
sort <&-                                     # status ours 0, real 2  [unreadable stdin taken as empty, status 0]
tail <d                                      # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
tail <&-                                     # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
uniq <d                                      # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
uniq <&-                                     # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
wc <d                                        # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
wc <&-                                       # status ours 0, real 1; stdout ours b'      0       0       0\n', real b'0 0 0\n'  [unreadable stdin taken as empty, status 0]
unexpand <d                                  # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
unexpand <&-                                 # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
tsort <d                                     # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
tsort <&-                                    # status ours 0, real 1  [unreadable stdin taken as empty, status 0]
printf 'b\na\nc\n' | cksum --                # status ours 1, real 0; stdout ours b'', real b'2765378754 6\n'  [`--` not taken as end of options]
printf 'b\na\nc\n' | od -t x2 -t c           # stdout ours b'0000000   b  \\n   a  \\n   c  \\n\n0000006\n', real b'0000000    0a62    0a61    0a63\n          [several -t: only the last is shown, status 0]
```

## Missing: POSIX or the real tool does it, ours refuses (option, operand or form lacking; some are GNU extensions, see TOOLS.md) (80)

```
paste                                        # status ours 2, real 0
cal                                          # status ours 64, real 0; stdout ours b'', real b'    January 2027      \nSu Mo Tu We Th Fr'..
iconv                                        # status ours 1, real 0
patch                                        # status ours 2, real 0
awk                                          # status ours 2, real 0
cat -- a                                     # status ours 2, real 0; stdout ours b'', real b'b\na\nc\n'
more nofile                                  # status ours 2, real 0
more d                                       # status ours 2, real 0; stdout ours b'', real b'\n*** d: directory ***\n\n'
more -- a                                    # status ours 2, real 0; stdout ours b'', real b'::::::::::::::\na\n::::::::::::::\nb\na\nc\n'
cat big                                      # status ours 2, real 0; stdout ours b'', real b'xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx'..
cat -- -x                                    # status ours 2, real 0; stdout ours b'', real b'dash\n'
grep -f a a                                  # status ours 2, real 0; stdout ours b'', real b'b\na\nc\n'
sed -f a                                     # status ours 1, real 0
sed 'w out' a                                # status ours 1, real 0; stdout ours b'', real b'b\na\nc\n'
sed 1,2y/ab/cd/ a                            # status ours 1, real 0; stdout ours b'', real b'd\nc\nc\n'
printf '2\n10\n' | sort -n                   # status ours 2, real 0; stdout ours b'', real b'2\n10\n'
printf '1 a\n2 a\n' | uniq -f 1              # status ours 1, real 0; stdout ours b'', real b'1 a\n'
printf 'xa\nya\n' | uniq -s 1                # status ours 1, real 0; stdout ours b'', real b'xa\n'
diff -r d d                                  # status ours 2, real 0
join -a 2 j1 j2                              # status ours 1, real 0; stdout ours b'', real b'1 a c\n3 d\n'
join -o 1.1 j1 j2                            # status ours 1, real 0; stdout ours b'', real b'1\n'
join -e - j1 j2                              # status ours 1, real 0; stdout ours b'', real b'1 a c\n'
join -1 1 j1 j2                              # status ours 1, real 0; stdout ours b'', real b'1 a c\n'
join -t '' j1 j2                             # status ours 1, real 0
paste a b a                                  # status ours 1, real 0; stdout ours b'', real b'b\tb\tb\na\tx\ta\nc\tc\tc\n'
paste a                                      # status ours 2, real 0; stdout ours b'', real b'b\na\nc\n'
paste -s a                                   # status ours 2, real 0; stdout ours b'', real b'b\ta\tc\n'
dirname a b                                  # status ours 1, real 0; stdout ours b'', real b'.\n.\n'
test -e a                                    # status ours 2, real 0
test -f a                                    # status ours 2, real 0
test -d d                                    # status ours 2, real 0
test -r a                                    # status ours 2, real 0
test a -a b                                  # status ours 2, real 0
test 1 = 1 -a 2                              # status ours 2, real 0
test 99999999999999999999 -gt 1              # status ours 2, real 0
test ' 1 ' -eq 1                             # status ours 2, real 0
expr abc : 'a.*'                             # status ours 2, real 0; stdout ours b'', real b'3\n'
expr 1 + 2 + 3                               # status ours 2, real 0; stdout ours b'', real b'6\n'
expr 9223372036854775807 + 1                 # status ours 2, real 0; stdout ours b'', real b'9223372036854775808\n'
expr 1099511627776 + 1                       # status ours 2, real 0; stdout ours b'', real b'1099511627777\n'
printf %d 010                                # status ours 1, real 0; stdout ours b'', real b'8'
printf %d 0x10                               # status ours 1, real 0; stdout ours b'', real b'16'
printf %d ''\''a'                            # status ours 1, real 0; stdout ours b'', real b'97'
printf %5s a                                 # status ours 1, real 0; stdout ours b'', real b'    a'
printf %x 1                                  # status ours 1, real 0; stdout ours b'', real b'1'
printf %b 'a\n'                              # status ours 1, real 0; stdout ours b'', real b'a\n'
cal 2026                                     # status ours 64, real 0; stdout ours b'', real b'                            2026\n      J'..
printf 'x\n' | tee o                         # status ours 1, real 0
dd if=a                                      # status ours 1, real 0; stdout ours b'', real b'b\na\nc\n'
dd of=o                                      # status ours 1, real 0
printf ab | dd ibs=1                         # status ours 1, real 0; stdout ours b'', real b'ab'
iconv -l                                     # status ours 1, real 0; stdout ours b'', real b'437//\n500//\n500V1//\n850//\n851//\n852//\n85'..
printf a | iconv -c -f LATIN1 -t UTF-8       # status ours 1, real 0; stdout ours b'', real b'a'
awk 'BEGIN{print 1/0}'                       # status ours 2, real 0; stdout ours b'', real b'inf\n'
awk -f a                                     # status ours 2, real 0
awk 'BEGIN{print 1.5}'                       # status ours 2, real 0; stdout ours b'', real b'1.5\n'
patch nofile                                 # status ours 2, real 0
printf 'b\na\nc\n' | head -n -1              # status ours 1, real 0; stdout ours b'', real b'b\na\n'
printf 'b\na\nc\n' | head -n +2              # status ours 1, real 0; stdout ours b'', real b'b\na\n'
printf 'b\na\nc\n' | head -2                 # status ours 1, real 0; stdout ours b'', real b'b\na\n'
printf 'b\na\nc\n' | tail -2                 # status ours 1, real 0; stdout ours b'', real b'a\nc\n'
printf 'b\na\nc\n' | head -n 1 -c 1          # status ours 1, real 0; stdout ours b'', real b'b'
printf 'b\na\nc\n' | tail -n 1 -c 1          # status ours 1, real 0; stdout ours b'', real b'\n'
printf 'b\na\nc\n' | head -q                 # status ours 1, real 0; stdout ours b'', real b'b\na\nc\n'
printf 'b\na\nc\n' | tail -q                 # status ours 1, real 0; stdout ours b'', real b'b\na\nc\n'
printf 'b\na\nc\n' | head -n ' 1'            # status ours 1, real 0; stdout ours b'', real b'b\n'
printf 'b\na\nc\n' | tail -n ' 1'            # status ours 1, real 0; stdout ours b'', real b'c\n'
printf 'b\na\nc\n' | head -n 1k              # status ours 1, real 0; stdout ours b'', real b'b\na\nc\n'
printf 'b\na\nc\n' | tail -n 1k              # status ours 1, real 0; stdout ours b'', real b'b\na\nc\n'
printf 'b\na\nc\n' | wc -L                   # status ours 1, real 0; stdout ours b'', real b'1\n'
printf 'b\na\nc\n' | sort -k 1               # status ours 2, real 0; stdout ours b'', real b'a\nb\nc\n'
printf 'b\na\nc\n' | sort -o o               # status ours 2, real 0
printf 'b\na\nc\n' | sort -t :               # status ours 2, real 0; stdout ours b'', real b'a\nb\nc\n'
printf 'b\na\nc\n' | sort -b -d -f -i        # status ours 2, real 0; stdout ours b'', real b'a\nb\nc\n'
printf 'a\tb\n        c\n' | expand -t 4,8   # status ours 1, real 0; stdout ours b'', real b'a   b\n        c\n'
printf 'a\tb\n        c\n' | unexpand -a -t 2,4 # status ours 1, real 0; stdout ours b'', real b'a\tb\n\t\t    c\n'
printf 'b\na\nc\n' | nl -n rz                # status ours 1, real 0; stdout ours b'', real b'000001\tb\n000002\ta\n000003\tc\n'
printf 'b\na\nc\n' | od -j 1                 # status ours 1, real 0; stdout ours b'', real b'0000001 060412 061412 000012\n0000006\n'
printf 'b\na\nc\n' | od -N 1                 # status ours 1, real 0; stdout ours b'', real b'0000000 000142\n0000001\n'
printf 'b\na\nc\n' | strings -t x            # status ours 1, real 0
```

## File operand (or `-`) given to a tool that reads stdin only (148)

```
cksum -- a                                   # status ours 1, real 0
printf 'q\n' | cksum -                       # status ours 1, real 0
expand -- a                                  # status ours 1, real 0
printf 'q\n' | expand -                      # status ours 1, real 0
fold -- a                                    # status ours 1, real 0
printf 'q\n' | fold -                        # status ours 1, real 0
nl -- a                                      # status ours 1, real 0
printf 'q\n' | nl -                          # status ours 1, real 0
od d                                         # stdout ours b'', real b'0000000\n'
od -- a                                      # status ours 1, real 0
printf 'q\n' | od -                          # status ours 1, real 0
sort -- a                                    # status ours 2, real 0
printf 'q\n' | sort -                        # status ours 2, real 0
strings -- a                                 # status ours 1, real 0
tail -- a                                    # status ours 1, real 0
printf 'q\n' | tail -                        # status ours 1, real 0
head -- a                                    # status ours 1, real 0
printf 'q\n' | head -                        # status ours 1, real 0
uniq -- a                                    # status ours 1, real 0
printf 'q\n' | uniq -                        # status ours 1, real 0
wc d                                         # stdout ours b'', real b'      0       0       0 d\n'
wc -- a                                      # status ours 1, real 0
printf 'q\n' | wc -                          # status ours 1, real 0
unexpand -- a                                # status ours 1, real 0
printf 'q\n' | unexpand -                    # status ours 1, real 0
uudecode nofile                              # status ours 1, real 4
uudecode d                                   # status ours 1, real 2
uudecode -- a                                # status ours 1, real 2
printf 'q\n' | uudecode -                    # status ours 1, real 4
cksum a nofile b                             # stdout ours b'', real b'2765378754 6 a\n803355205 6 b\n'
cksum a b                                    # status ours 1, real 0
cksum a >&-                                  # status ours 2, real 1
cksum z                                      # status ours 1, real 0
cksum big                                    # status ours 1, real 0
cksum -- -x                                  # status ours 1, real 0
expand a nofile b                            # stdout ours b'', real b'b\na\nc\nb\nx\nc\n'
expand a b                                   # status ours 1, real 0
expand a >&-                                 # status ours 2, real 1
expand z                                     # status ours 1, real 0
expand big                                   # status ours 1, real 0
expand -- -x                                 # status ours 1, real 0
sort a b                                     # status ours 2, real 0
sort z                                       # status ours 2, real 0
sort big                                     # status ours 2, real 0
sort -- -x                                   # status ours 2, real 0
wc a nofile b                                # stdout ours b'', real b' 3  3  6 a\n 3  3  6 b\n 6  6 12 total\n'
wc a b                                       # status ours 1, real 0
wc a >&-                                     # status ours 2, real 1
wc z                                         # status ours 1, real 0
wc big                                       # status ours 1, real 0
wc -- -x                                     # status ours 1, real 0
head a nofile b                              # stdout ours b'', real b'==> a <==\nb\na\nc\n\n==> b <==\nb\nx\nc\n'
head a b                                     # status ours 1, real 0
head a >&-                                   # status ours 2, real 1
head z                                       # status ours 1, real 0
head big                                     # status ours 1, real 0
head -- -x                                   # status ours 1, real 0
tail a nofile b                              # stdout ours b'', real b'==> a <==\nb\na\nc\n\n==> b <==\nb\nx\nc\n'
tail a b                                     # status ours 1, real 0
tail a >&-                                   # status ours 2, real 1
tail z                                       # status ours 1, real 0
tail big                                     # status ours 1, real 0
tail -- -x                                   # status ours 1, real 0
od a nofile b                                # stdout ours b'', real b'0000000 005142 005141 005143 005142 0051'..
od a b                                       # status ours 1, real 0
od a >&-                                     # status ours 2, real 1
od z                                         # status ours 1, real 0
od big                                       # status ours 1, real 0
od -- -x                                     # status ours 1, real 0
nl a nofile b                                # stdout ours b'', real b'     1\tb\n     2\ta\n     3\tc\n     4\tb\n    '..
nl a b                                       # status ours 1, real 0
nl a >&-                                     # status ours 2, real 1
nl z                                         # status ours 1, real 0
nl big                                       # status ours 1, real 0
nl -- -x                                     # status ours 1, real 0
fold a nofile b                              # stdout ours b'', real b'b\na\nc\nb\nx\nc\n'
fold a b                                     # status ours 1, real 0
fold a >&-                                   # status ours 2, real 1
fold z                                       # status ours 1, real 0
fold big                                     # status ours 1, real 0
fold -- -x                                   # status ours 1, real 0
strings a b                                  # status ours 1, real 0
strings a >/dev/full                         # status ours 1, real 0
strings a >&-                                # status ours 2, real 0
strings z                                    # status ours 1, real 0
strings big                                  # status ours 1, real 0
strings -- -x                                # status ours 1, real 0
head -n -1 a                                 # status ours 1, real 0
tail -n -1 a                                 # status ours 1, real 0
head -n 0 a                                  # status ours 1, real 0
tail -n 0 a                                  # status ours 1, real 0
head -n +2 a                                 # status ours 1, real 0
tail -n +2 a                                 # status ours 1, real 0
head -c 2 a                                  # status ours 1, real 0
tail -c 2 a                                  # status ours 1, real 0
head -2 a                                    # status ours 1, real 0
tail -2 a                                    # status ours 1, real 0
head -n2 a                                   # status ours 1, real 0
tail -n2 a                                   # status ours 1, real 0
head -n 1 -c 1 a                             # status ours 1, real 0
tail -n 1 -c 1 a                             # status ours 1, real 0
head -q a                                    # status ours 1, real 0
tail -q a                                    # status ours 1, real 0
head -n ' 1' a                               # status ours 1, real 0
tail -n ' 1' a                               # status ours 1, real 0
head -n 1k a                                 # status ours 1, real 0
tail -n 1k a                                 # status ours 1, real 0
head a b -n 1                                # stdout ours b'', real b'==> a <==\nb\na\nc\n\n==> b <==\nb\nx\nc\n'
tail a b                                     # status ours 1, real 0
tail -f a </dev/null                         # status ours 1, real timeout
wc -l a b                                    # status ours 1, real 0
wc -c -m a                                   # status ours 1, real 0
wc a                                         # status ours 1, real 0
wc -lw a                                     # status ours 1, real 0
wc -L a                                      # status ours 1, real 0
sort -c a                                    # status ours 2, real 1
sort -C a                                    # status ours 2, real 1
sort -m a b                                  # status ours 2, real 0
sort -k 1 a                                  # status ours 2, real 0
sort -o o a                                  # status ours 2, real 0
sort -t : a                                  # status ours 2, real 0
sort -b -d -f -i a                           # status ours 2, real 0
sort n                                       # status ours 2, real 0
uniq a o                                     # status ours 1, real 0
cut -b 1 a b                                 # status ours 1, real 0
cut -b 1 -n a                                # status ours 1, real 0
cut -b 1- n                                  # status ours 1, real 0
fold -w 1 -b t                               # status ours 1, real 0
expand -t 4,8 t                              # status ours 1, real 0
unexpand -a -t 2,4 t                         # status ours 1, real 0
nl -n rz a                                   # status ours 1, real 0
nl -p -f a a                                 # status ours 1, real 0
od a                                         # status ours 1, real 0
od -j 1 a                                    # status ours 1, real 0
od -N 1 a                                    # status ours 1, real 0
od -t x2 -t c a                              # status ours 1, real 0
od a +1                                      # status ours 1, real 0
strings -t x a                               # status ours 1, real 0
uuencode a name                              # status ours 1, real 0
iconv -f LATIN1 -t UTF-8 a                   # status ours 1, real 0
printf 'b\nx\nc\n' | cksum a nofile          # stdout ours b'', real b'2765378754 6 a\n'
printf 'b\nx\nc\n' | expand a nofile         # stdout ours b'', real b'b\na\nc\n'
printf 'b\nx\nc\n' | wc a nofile             # stdout ours b'', real b'3 3 6 a\n3 3 6 total\n'
printf 'b\nx\nc\n' | head a nofile           # stdout ours b'', real b'==> a <==\nb\na\nc\n'
printf 'b\nx\nc\n' | tail a nofile           # stdout ours b'', real b'==> a <==\nb\na\nc\n'
printf 'b\nx\nc\n' | od a nofile             # stdout ours b'', real b'0000000 005142 005141 005143\n0000006\n'
printf 'b\nx\nc\n' | nl a nofile             # stdout ours b'', real b'     1\tb\n     2\ta\n     3\tc\n'
printf 'b\nx\nc\n' | fold a nofile           # stdout ours b'', real b'b\na\nc\n'
```

## Other differences (read by hand below) (21)

```
grep -E -F a a                               # status ours 0, real 2; stdout ours b'a\n', real b''
cmp -l a b                                   # status ours 2, real 1; stdout ours b'', real b'3 141 170\n'
comm a b                                     # status ours 0, real 1
printf 'a\n' | comm - -                      # status ours 0, real 1
comm -123 a b                                # status ours 0, real 1
diff -c a b                                  # status ours 2, real 1; stdout ours b'', real b'*** a\tFri Jan  1 00:43:07 2027\n--- b\tFri'..
diff -e a b                                  # status ours 2, real 1; stdout ours b'', real b'2c\nx\n.\n'
diff -b a b                                  # status ours 2, real 1; stdout ours b'', real b'2c2\n< a\n---\n> x\n'
diff z a                                     # stdout ours b'1c1,3\n< a\x00b\n---\n> b\n> a\n> c\n', real b'Binary files z and a differ\n'
diff -C 1 a b                                # status ours 2, real 1; stdout ours b'', real b'*** a\tFri Jan  1 00:43:07 2027\n--- b\tFri'..
printf a | tr '[:nope:]' b                   # status ours 0, real 1; stdout ours b'a', real b''
printf a | tr '[a*]' b                       # status ours 0, real 1; stdout ours b'b', real b''
basename -x                                  # status ours 0, real 1; stdout ours b'-x\n', real b''
printf '\101\c'                              # stdout ours b'A\\c', real b'A'
printf %d 99999999999999999999               # stdout ours b'', real b'9223372036854775807'
echo -n a                                    # stdout ours b'-n a\n', real b'a'
echo 'a\nb'                                  # stdout ours b'a\\nb\n', real b'a\nb\n'
printf 'a b b a' | tsort                     # stdout ours b'', real b'a\nb\n'
printf 'b\na\nc\n' | head -n 99999999999999999999 # status ours 0, real 1; stdout ours b'b\na\nc\n', real b''
printf 'b\na\nc\n' | tail -n 99999999999999999999 # status ours 0, real 1; stdout ours b'b\na\nc\n', real b''
printf 'b\na\nc\n' | tail -f </dev/null      # status ours 1, real timeout
```

## Only the non-zero status differs, or a write error: allowed where POSIX says >0 (44)

```
comm                                         # status ours 2, real 1
join                                         # status ours 2, real 1
uuencode                                     # status ours 1, real 64
uudecode                                     # status ours 1, real 2
cat nofile                                   # status ours 2, real 1
cat d                                        # status ours 2, real 1
cat a >/dev/full                             # status ours 2, real 1
cat a >&-                                    # status ours 2, real 1
echo a >/dev/full                            # status ours 2, real 1
printf x >/dev/full                          # status ours 2, real 1
basename a >/dev/full                        # status ours 2, real 1
cmp a                                        # status ours 2, real 1
comm a nofile                                # status ours 2, real 1
comm a                                       # status ours 2, real 1
comm a d                                     # status ours 2, real 1
join j1 nofile                               # status ours 2, real 1
join j1                                      # status ours 2, real 1
paste a nofile                               # status ours 2, real 1
test -s e                                    # status ours 2, real 1
printf 'garbage\n' | uudecode                # status ours 1, real 2
printf 'begin 644 x\n' | uudecode            # status ours 1, real 2
cat <d                                       # status ours 2, real 1
cat <&-                                      # status ours 2, real 1
sed p <d                                     # status ours 2, real 4
sed p <&-                                    # status ours 2, real 4
printf 'b\na\nc\n' | cksum >/dev/full        # status ours 2, real 1
printf 'b\na\nc\n' | cksum >&-               # status ours 2, real 1
printf 'b\na\nc\n' | expand >/dev/full       # status ours 2, real 1
printf 'b\na\nc\n' | expand >&-              # status ours 2, real 1
printf 'b\na\nc\n' | wc >/dev/full           # status ours 2, real 1
printf 'b\na\nc\n' | wc >&-                  # status ours 2, real 1
printf 'b\na\nc\n' | head >/dev/full         # status ours 2, real 1
printf 'b\na\nc\n' | head >&-                # status ours 2, real 1
printf 'b\na\nc\n' | tail >/dev/full         # status ours 2, real 1
printf 'b\na\nc\n' | tail >&-                # status ours 2, real 1
printf 'b\na\nc\n' | od >/dev/full           # status ours 2, real 1
printf 'b\na\nc\n' | od >&-                  # status ours 2, real 1
printf 'b\na\nc\n' | nl >/dev/full           # status ours 2, real 1
printf 'b\na\nc\n' | nl >&-                  # status ours 2, real 1
printf 'b\na\nc\n' | fold >/dev/full         # status ours 2, real 1
printf 'b\na\nc\n' | fold >&-                # status ours 2, real 1
printf 'b\na\nc\n' | strings >&-             # status ours 2, real 0
printf 'b\na\nc\n' | sort -c                 # status ours 2, real 1
printf 'b\na\nc\n' | sort -C                 # status ours 2, real 1
```

## --help, unknown options: POSIX requires neither --help nor a particular status (59)

```
cat -Z                                       # status ours 2, real 1
cat --help                                   # status ours 2, real 0; stdout ours b'', real b'Usage: /usr/bin/cat [OPTION]... [FILE]..'..
cat --nosuchoption                           # status ours 2, real 1
cksum --help                                 # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/cksum [OPTION]... [FILE]'..
cut --help                                   # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/cut OPTION... [FILE]...\n'..
expand --help                                # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/expand [OPTION]... [FILE'..
fold --help                                  # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/fold [OPTION]... [FILE].'..
grep --help                                  # status ours 2, real 0; stdout ours b'', real b'Usage: grep [OPTION]... PATTERNS [FILE].'..
head --help                                  # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/head [OPTION]... [FILE].'..
nl --help                                    # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/nl [OPTION]... [FILE]...'..
od --help                                    # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/od [OPTION]... [FILE]...'..
sed --help                                   # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/sed [OPTION]... {script-'..
sort --help                                  # status ours 2, real 0; stdout ours b'', real b'Usage: /usr/bin/sort [OPTION]... [FILE].'..
strings --help                               # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/strings [option(s)] [fil'..
tail --help                                  # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/tail [OPTION]... [FILE].'..
tr --help                                    # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/tr [OPTION]... STRING1 ['..
uniq --help                                  # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/uniq [OPTION]... [INPUT '..
wc --help                                    # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/wc [OPTION]... [FILE]...'..
unexpand --help                              # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/unexpand [OPTION]... [FI'..
tsort --help                                 # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/tsort [OPTION] [FILE]\nWr'..
paste -Z                                     # status ours 2, real 1
paste --help                                 # status ours 2, real 0; stdout ours b'', real b'Usage: /usr/bin/paste [OPTION]... [FILE]'..
paste --nosuchoption                         # status ours 2, real 1
comm -Z                                      # status ours 2, real 1
comm --help                                  # status ours 2, real 0; stdout ours b'', real b'Usage: /usr/bin/comm [OPTION]... FILE1 F'..
comm --nosuchoption                          # status ours 2, real 1
cmp --help                                   # status ours 2, real 0; stdout ours b'', real b'Usage: /usr/bin/cmp [OPTION]... FILE1 [F'..
join -Z                                      # status ours 2, real 1
join --help                                  # status ours 2, real 0; stdout ours b'', real b'Usage: /usr/bin/join [OPTION]... FILE1 F'..
join --nosuchoption                          # status ours 2, real 1
diff --help                                  # status ours 2, real 0; stdout ours b'', real b'Usage: /usr/bin/diff [OPTION]... FILES\nC'..
dd --help                                    # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/dd [OPERAND]...\n  or:  /'..
tee --help                                   # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/tee [OPTION]... [FILE]..'..
basename -Z                                  # status ours 0, real 1; stdout ours b'-Z\n', real b''
basename --help                              # stdout ours b'--help\n', real b'Usage: /usr/bin/basename NAME [SUFFIX]\n '..
basename --nosuchoption                      # status ours 0, real 1; stdout ours b'--nosuchoption\n', real b''
dirname -Z                                   # status ours 0, real 1; stdout ours b'.\n', real b''
dirname --help                               # stdout ours b'.\n', real b'Usage: /usr/bin/dirname [OPTION] NAME...'..
dirname --nosuchoption                       # status ours 0, real 1; stdout ours b'.\n', real b''
expr --help                                  # stdout ours b'--help\n', real b'Usage: /usr/bin/expr EXPRESSION\n  or:  /'..
printf --help                                # stdout ours b'--help', real b'Usage: /usr/bin/printf FORMAT [ARGUMENT]'..
uuencode --help                              # status ours 1, real 0; stdout ours b'', real b'uuencode (GNU sharutils) - encode a file'..
uudecode --help                              # status ours 1, real 0; stdout ours b'', real b'uudecode (GNU sharutils) - decode an enc'..
iconv -Z                                     # status ours 1, real 64
iconv --help                                 # status ours 1, real 0; stdout ours b'', real b'Usage: iconv [OPTION...] [FILE...]\nConve'..
iconv --nosuchoption                         # status ours 1, real 64
more -Z                                      # status ours 2, real 1
more --help                                  # status ours 2, real 0; stdout ours b'', real b'\nUsage:\n more [options] <file>...\n\nDispl'..
more --nosuchoption                          # status ours 2, real 1
patch -Z                                     # status ours 2, real 0
patch --help                                 # status ours 2, real 0; stdout ours b'', real b'Usage: /usr/bin/patch [OPTION]... [ORIGF'..
pathchk --help                               # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/pathchk [OPTION]... NAME'..
true --help                                  # stdout ours b'', real b'Usage: /usr/bin/true [ignored command li'..
false --help                                 # stdout ours b'', real b'Usage: /usr/bin/false [ignored command l'..
awk --help                                   # status ours 2, real 0; stdout ours b'', real b'Usage: mawk [Options] [Program] [file ..'..
gettext -Z                                   # status ours 0, real 1; stdout ours b'-Z', real b''
gettext --help                               # stdout ours b'--help', real b'Usage: /usr/bin/gettext [OPTION] [[TEXTD'..
gettext --nosuchoption                       # status ours 0, real 1; stdout ours b'--nosuchoption', real b''
ngettext --help                              # status ours 1, real 0; stdout ours b'', real b'Usage: /usr/bin/ngettext [OPTION] [TEXTD'..
```

The test suites of toybox and busybox: [SUITES.md](SUITES.md).
