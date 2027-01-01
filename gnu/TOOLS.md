<!-- SPDX-License-Identifier: GPL-2.0-only -->
**75 of 96 tools work, 16 partly, 5 not.** My cases: 805 of 846 give the same screen and status in the sandbox as on Linux; the disk was unchanged after each.
**Missing most often:** a second process (pipes in `ash`, `xargs`, `-exec`, `zcat`, `tar -z`), then a clock (`dd`, `shuf`, `date`), then writing files.
**Next three, by tools gained:** a clock that counts (`dd`, `shuf`, `date`); processes (`xargs`, `zcat`, `ash`, `sh`); files that can be written (`split`, `sed -i`, `patch`, `ed`, `tar -x`).

# Tools of Alpine 3.25 in the sandbox
One program, `busybox` 1.38.0-r13 (GPL-2.0-only), 525 KiB; typed as `r:2 busybox TOOL WORDS`. `awk` a second time: the One True AWK (Lucent licence), 186 KiB, `r:2 nawk -f PROG FILE`. The limit is 1 MiB of program and 16 MiB for `malloc`.
"My cases": the same screen and status as the same source and Alpine config built for Linux with musl. "Suite": busybox's own testsuite, right in LeanBox / right on Linux of the tests that are one plain command; "not run": needs a shell, is switched off in Alpine's config, or needs a 0 byte on standard input. A test that is wrong on both sides is mostly one whose setup (links, directories) my runner does not make. "GNU": cases where busybox says something else than Ubuntu's GNU tool.

| tool | | my cases | suite | as in Alpine | GNU differs | what is missing or odd |
|---|---|---|---|---|---|---|
| `sed` | partly | 21 of 21 | 78 / 78 of 79 ; 17 not run | yes | 6 | no `-i`. Against GNU: no `-z`, `\\x20` in a pattern means something else; other messages and statuses |
| `grep` | works | 26 of 26 | 19 / 19 of 21 ; 30 not run | yes | 2 |  |
| `egrep` | works | 8 of 8 |  | yes |  |  |
| `fgrep` | works | 8 of 8 |  | yes |  |  |
| `awk` | partly | 17 of 19 | 83 / 84 of 85 ; 8 not run | yes |  | no `system()`, `print \| cmd`, `cmd \| getline` (no processes); writes only into `/wN` |
| `cat` | works | 14 of 14 | 4 / 4 of 4 | yes |  |  |
| `head` | works | 15 of 15 | 3 / 3 of 3 | yes |  |  |
| `tail` | works | 13 of 13 | 2 not run | yes |  |  |
| `wc` | works | 15 of 15 |  | yes |  |  |
| `sort` | partly | 19 of 19 | 24 / 24 of 24 ; 1 not run | yes | 5 | no `-o` into a file of the volume. Against GNU: other messages |
| `uniq` | works | 14 of 14 | 9 / 9 of 10 ; 4 not run | yes |  |  |
| `cut` | works | 14 of 14 | 36 / 36 of 36 ; 5 not run | yes |  |  |
| `tr` | works | 10 of 10 | 5 / 5 of 5 | yes |  |  |
| `nl` | works | 11 of 11 | 3 / 3 of 3 | yes |  |  |
| `paste` | works | 13 of 13 |  | yes |  |  |
| `comm` | works | 9 of 9 | 8 / 8 of 8 | yes |  |  |
| `fold` | works | 12 of 12 | 2 / 2 of 2 ; 1 not run | yes |  |  |
| `expand` | works | 10 of 10 | 1 / 1 of 1 | yes |  |  |
| `unexpand` | works | 10 of 10 | 23 / 23 of 23 | yes |  |  |
| `seq` | works | 9 of 9 | 22 / 22 of 22 ; 3 not run | yes |  |  |
| `tac` | works | 9 of 9 |  | yes |  |  |
| `rev` | works | 9 of 9 | 4 / 4 of 4 | yes |  |  |
| `od` | works | 13 of 13 | 20 / 20 of 20 ; 6 not run | yes |  |  |
| `hexdump` | works | 10 of 10 | 13 not run | yes |  |  |
| `hd` | works | 8 of 8 |  | yes |  |  |
| `xxd` | works | 10 of 10 | 4 / 4 of 4 ; 5 not run | yes |  |  |
| `strings` | works | 10 of 10 |  | yes |  |  |
| `base64` | works | 11 of 11 |  | yes |  |  |
| `base32` | works | 10 of 10 |  | switched on by us |  |  |
| `sha256sum` | works | 10 of 10 |  | yes |  |  |
| `sha1sum` | works | 10 of 10 | 3 / 3 of 3 ; 1 not run | yes |  |  |
| `sha512sum` | works | 10 of 10 |  | yes |  |  |
| `sha3sum` | works | 10 of 10 |  | yes |  |  |
| `md5sum` | works | 10 of 10 |  | yes |  |  |
| `cksum` | works | 9 of 9 |  | yes |  |  |
| `crc32` | works | 9 of 9 |  | switched on by us |  |  |
| `sum` | works | 11 of 11 | 3 not run | yes |  |  |
| `expr` | works | 12 of 12 |  | yes |  |  |
| `printf` | works | 11 of 11 | 3 / 3 of 3 ; 21 not run | yes |  |  |
| `echo` | works | 8 of 8 |  | yes |  |  |
| `test` | works | 14 of 15 | 17 not run | yes |  | `-r` says yes for a block without a right: it reads the mode bits as uid 0 |
| `[` | works | 5 of 5 |  | yes |  |  |
| `[[` | works | 5 of 5 |  | yes |  |  |
| `factor` | works | 10 of 10 | 12 / 12 of 12 ; 1 not run | yes |  |  |
| `shuf` | no | 3 of 9 |  | yes |  | wants a clock (only `-r -e` ran) |
| `tsort` | works | 9 of 9 | 10 / 10 of 10 | switched on by us |  |  |
| `basename` | works | 7 of 7 |  | yes |  |  |
| `dirname` | works | 6 of 6 |  | yes |  |  |
| `true` | works | 5 of 5 |  | yes |  |  |
| `false` | works | 5 of 5 |  | yes |  |  |
| `yes` | works | 1 of 1 |  | yes |  |  |
| `printenv` | works | 4 of 4 |  | yes |  |  |
| `env` | partly | 2 of 4 |  | yes |  | prints and sets; cannot start a program |
| `pwd` | works | 5 of 5 |  | yes |  |  |
| `date` | partly | 5 of 6 |  | yes |  | `-d` works; without it says 1970 (no clock) |
| `uname` | works | 5 of 5 |  | yes |  | says LeanBox |
| `nproc` | works | 5 of 5 |  | yes |  | says 1 |
| `id` | works | 5 of 5 |  | yes |  | says `uid=0 gid=0`: no users |
| `ls` | works | 7 of 8 | 0 / 0 of 3 | yes |  | says once that there is no clock; colour codes show as `\x1b[..` |
| `stat` | works | 6 of 6 |  | yes |  |  |
| `readlink` | works | 5 of 5 | 2 / 2 of 6 | yes |  |  |
| `realpath` | works | 5 of 5 | 6 / 6 of 10 | yes |  |  |
| `du` | works | 5 of 5 |  | yes |  | sizes on FAT differ from another file system's |
| `find` | partly | 7 of 9 | 6 / 6 of 6 ; 6 not run | yes |  | no `-exec`, no `-delete` |
| `tree` | works | 5 of 5 | 1 / 1 of 2 ; 2 not run | yes |  |  |
| `which` | works | 5 of 5 |  | yes |  |  |
| `xargs` | no | 0 of 6 | 0 / 0 of 8 ; 3 not run | yes |  | starts processes |
| `tee` | works | 6 of 6 |  | yes |  |  |
| `split` | no | 5 of 5 |  | yes |  | writes new files: the volume is read only |
| `dd` | no | 1 of 10 |  | yes |  | wants a clock |
| `diff` | partly | 12 of 13 | 18 not run | yes | 8 | two files; not with standard input (it wants a file in /tmp). Default output is unified (`-u`), GNU's is not |
| `cmp` | partly | 12 of 12 | 5 not run | yes |  |  |
| `patch` | partly | 8 of 9 | 11 not run | switched on by us |  | only with `-o` to the screen or `--dry-run`: files are read only |
| `bc` | works | 9 of 9 | 67 / 67 of 67 ; 28 not run | yes |  |  |
| `dc` | works | 10 of 10 | 22 / 22 of 22 ; 14 not run | yes |  |  |
| `ed` | partly | 9 of 9 | 0 / 2 of 2 | switched on by us |  | edits in memory; cannot save over the file |
| `vi` | partly | 11 of 11 | | switched on by us (Alpine has it off) | | keys only from standard input; see below |
| `getopt` | works | 6 of 6 |  | yes |  |  |
| `uuencode` | works | 7 of 7 | 2 / 2 of 2 ; 17 not run | yes |  |  |
| `uudecode` | works | 5 of 5 |  | yes |  |  |
| `gzip` | partly | 9 of 9 |  | yes |  | `-c`, `-dc`, `-t`; not in place |
| `gunzip` | works | 5 of 5 |  | yes |  |  |
| `zcat` | no | 2 of 5 |  | yes |  | starts a second process: use `gunzip -c` |
| `bzip2` | works | 5 of 5 |  | yes |  |  |
| `bunzip2` | works | 5 of 5 |  | yes |  |  |
| `bzcat` | works | 5 of 5 | 2 not run | yes |  |  |
| `unxz` | works | 5 of 5 |  | yes |  |  |
| `xzcat` | works | 5 of 5 |  | yes |  |  |
| `unlzma` | works | 4 of 5 | 3 not run | yes |  | 16 MiB of memory |
| `lzcat` | works | 5 of 5 |  | yes |  |  |
| `unzip` | works | 5 of 5 | 4 not run | yes |  |  |
| `tar` | partly | 8 of 10 | 17 not run | yes |  | lists and prints (`-t`, `-xO`); no extraction, no `-z` |
| `cpio` | partly | 5 of 5 | 10 not run | yes |  | lists only |
| `more` | works | 7 of 7 |  | yes |  |  |
| `ash` | partly | 10 of 13 |  | yes |  | no pipe, `$( )` or other program (`cat`, `sort`): they need a second process. Here-documents work |
| `sh` | partly | 5 of 5 |  | yes |  | as ash |

Against GNU: busybox `grep` has no `-b`; `diff` prints the unified form by default. `egrep`, `fgrep` are the same code as `grep`.

## awk
| | its tests | right |
|---|---|---|
| busybox awk | `awk.tests` of busybox's suite | 83 in LeanBox, 84 on Linux, of 85 |
| One True AWK (72e9b56) | its `bugs-fixed/*.awk` and `testdir/t.* p.*` | 235 in LeanBox, 249 on Linux, of 256 |

Both write into a space of `w:` with `print > "/w0"` (3 programs each, the same text as on Linux). `system()`, `cmd | getline`, `print | cmd`, `srand()` with the time: not there. One True AWK's `T.*` files are shell scripts and were not run.
Where One True AWK differs from Linux (16): 9 pipe to or from another program (`cmd | getline` then fails silently and the output is wrong or empty); 4 run out of memory (`regular expression too big: out of space`; on Linux they take 18 MiB, here 16 are for `malloc`); 2 write a file; 1 has no Linux answer to compare with (its output passes my limit). Its own expected outputs name the program `a.out`, so a few of `bugs-fixed` count as wrong on both sides.

All numbers are with `libc/` at 91c0e70a5.

## vi
busybox's `vi` runs on a script of keys: `r:KEYS r:2 busybox vi FILE` with the volume second, or `-c COMMAND`. The last screen is the same as on Linux, and `:w! /w0` saves into a space of `w:`. The script must begin with the answer a terminal gives when asked its size (`ESC[25;80R`), and Escape followed by more input is read as one key, so inserting text and leaving insert mode does not work from a file (the same on Linux). **It cannot be used by a person yet.** It lacks: keys while the program runs; a raw mode (`TCGETS`/`TCSETS` are refused, and it goes on); the size of the window (it asks with `ESC[999;999H ESC[6n` and also with `TIOCGWINSZ`, which `libc` answers with 25 by 80); a pause by which Escape is told from a sequence; saving the file itself. It sends `ESC[?1049h`, `ESC[?1049l` (second screen), `ESC[H`, `ESC[row;colH`, `ESC[J`, `ESC[K`, `ESC[7m`, `ESC[m`, `ESC[6n`, BEL: the sandbox shows them as text, on purpose. A proposal for the system is in `libc/VI.md`; nothing of it is built. The grid of letters that it writes into is `libc/term/`, not yet used in the box.
A bug of busybox (run under a terminal on Linux with 1.36.1 and with our 1.38.0; the same lines are in the source of the mirror github.com/mirror/busybox at 371fe9f, 2024-07; git.busybox.net could not be reached): `p` or `P` with nothing yanked goes on recording for `.`, so a later `.` replays itself without end. Keys `P .`.

## Not here
GNU sed, grep, coreutils and the rest: GPL-3.0-or-later, not used (an early trial ran GNU sed 4.9 and grep 3.11 here only, not passed on). Alpine's `bc` is GNU bc (GPL-3), so busybox's `bc`. `less`: needs a terminal. Alpine's `mawk`, `jq`, `xz`, `bzip2`, `dash`: not tried yet; busybox has `awk`, the `xz`/`bzip2` readers and `ash`.
