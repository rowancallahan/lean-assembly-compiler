# Command line tools written for nano

43 utilities of POSIX as real x86-64 Linux programs, and 5 small extra ones: the source is in `tools/`, nano compiles it, `cli_x86.c` puts the code into a program with arguments, files and stdin.
[POSIX.md](POSIX.md) goes through the full list of 155: 43 done, 14 in part, 83 need something nano lacks, 15 too big.

    ./build.sh OUT              # nano compiles all tools: OUT/cat, OUT/grep, .., and OUT/nanobox (no Lean needed)
    ./fuzz.py OUT 1000          # each against the real program: output bytes and exit status, random inputs
    ./fuzz.py --spec 200        # the same inputs against the *definition* that the theorem is about, evaluated in Lean
    ./prove.sh                  # each tool's theorem, in Lean (about a minute; `awk` three more)
    ./plant.py                  # mistakes planted in a copy of a tool: the fuzzer must find each (plants.txt)
    ./qemu.py OUT 50            # the tools' RISC-V and ARM code under QEMU against the x86-64 program
    OUT/nanobox wc -l < FILE    # one program with all tools, as BusyBox; OUT/box/wc is a link to it

`build.sh OUT TOOL ..`, `prove.sh TOOL ..` and `fuzz.py OUT N SEED TOOL ..` take single tools; `prove.sh --changed` takes the tools whose proof reads a file that differs from the upstream branch (before a push). A tool whose real program is missing is reported `NOT TESTED` and the run fails. `REF=DIR fuzz.py ..` looks for the real programs in DIR first: `cal` is in Ubuntu's `ncal`, `uuencode` in `sharutils`, `gettext` in `gettext-base`.
A tool is made of its own file and the pieces of `lib/` that its header names; its proof the same way from `proofs/`. nano has no imports: the scripts put the texts together.

**A trial:** `steps/` has `wc`, `tr` and `expand` as programs that take their input in pieces, so it may be longer than 1 MiB. For `wc` and `tr` it is proved that every way to cut an input below 4 GiB gives the output and status of the whole tool's specification (`Claim`, `steps/prove.sh`); for `expand` it is only tested. The loop that reads and calls is C, not proved. `steps/steps.py OUT` builds and tests them; the idea is in [STREAMING.md](../../notes/STREAMING.md).

## The tools

**full**: for all arguments, files and stdin (below 4 GiB, up to 255 arguments) the output and the exit status are what `spec` in `proofs/TOOL.lean` says, wrong options too. "Full" is about the options in this table, not about all of the real tool. **partial**: something smaller is proved.
Each of them equals the real program in the fuzzing (`tsort` and `diff`: as right as the real one, often another right answer), except as the last column says. Everything is with `LC_ALL=C`.

| tool | options | theorem | other than the real one |
|---|---|---|---|
| `asa` | | full | no real one here: fuzzed against a few lines of Python from the text of the standard |
| `awk` | `[-F SEP] [-v NAME=TEXT ..] PROGRAM [FILE ..]` | the output is what `spec` says, **or** a plain "no room" with status 2 | whole numbers up to 2^53 only; see below |
| `basename` | `NAME [SUFFIX]` | full | |
| `cal` | `[month] year` | full | not the month of today |
| `cat` | `FILE ..`, `-` | full, for files | no options; the launcher reads the files |
| `cksum` | `FILE ..` | full: the CRC bit by bit | |
| `cmp` | `-l -s` | full, stdout and stderr | two files; `-l` without the padding of the GNU one |
| `comm` | `-1 -2 -3` | full | does not say that the input is not sorted |
| `cut` | `-b -c -f -d -s` | full | no `-n`; a repeated option is no error |
| `dd` | `bs ibs obs cbs skip seek count`, sizes with `k b x`, `conv=lcase,ucase,swab,sync,block,unblock,noerror,notrunc` | full, stdout and stderr | no `if= of=`, no EBCDIC; sizes at most 16 MiB |
| `diff` | `-b`, `-c`, `-C N`, `-e`, `-f`, `-u`, `-U N`, `-q`; `-a -d` change nothing | full: the output is a way from the first file to the second, and a shortest one if there is one with up to 2000 changed lines | see below |
| `dirname` | `NAME` | full | |
| `echo` | | full | `-n` is a word (POSIX leaves it open) |
| `expand` | `-t TABLIST` | full | stops up to 65536 |
| `expr` | `[--] EXPRESSION`: `\| &`, comparisons, `+ -`, `* / %`, `:`, `( )` | full | `:` takes no calculated number as pattern, nor as string with `\( \)`; numbers of 64 bits, beyond them status 3; `+ WORD` is not GNU's quoting |
| `false`, `true` | | full | |
| `fold` | `-b -s -w` | full | |
| `gettext`, `ngettext` | `[-eE] [-d DOMAIN]`, with or without a domain; `gettext -s [-n]` | full | always as if there were no catalogue: the text itself, or one of the two by the number |
| `grep` | `PATTERN [FILE ..]`, `-e PATTERN ..`, `-E -F -G -c -l -q -i -n -s -v -x -w -h -H`, `-f FILE` | full: exactly the lines with a piece that the pattern fits | patterns: see below. No `-o`, `-r`; `-f`: the launcher turns the file into `-e`; `-h` wins over `-H`, `-q` over `-l` over `-c`; a missing file: status 2 and no output at all; at most 255 arguments |
| `head` | `-n -c`, `FILE ..` | full | both at once: status 1 |
| `iconv` | `-f LATIN1 -t UTF-8` | full | only this pair of names |
| `join` | `-t -a -v -1 -2 -o -e` | full (files sorted by their join field) | `-e` only with `-o`, as the standard says |
| `more` | `[-ceisu] [-n N] [-p CMD] [-t TAG] [FILE ..]` | full | only what it does when it does not write to a terminal: the files unchanged, `-s` |
| `nl` | `-p -b -h -f -d -l -n -w -s -v -i` | full | no blanks before a line without number, as the standard says |
| `od` | `-A -j -N -t -v -bcdosx`, types `a c d o u x` of 1, 2, 4, 8 bytes, several at a time | full | no `-t f`, no offset operand |
| `paste` | `-d -s`, `FILE ..`, `-` | full | no names in messages; without `-s` a file that cannot be read gives no output |
| `patch` | `-o - FILE`, the patch on stdin; `-c -n -u -s -l -R`, `-i FILE` (launcher); without `-o`: `FILE` is changed in place, without `FILE` the files the patch names, unified (`-pN`) (launcher, `patchtree.py`) | full, and it undoes `diff`: patch (a, diff a b) = b | see below |
| `pathchk` | `-p -P` | full | without `-p` it would need the file system: status 1 |
| `printf` | POSIX `printf` without floats: `%[n$]` flags, width, precision, `%s %b %c %d %i %u %o %x %X`, C constants | full, stdout and stderr | one message for every fault; width and precision at most 1000000; `\c` after an error still gives status 1 |
| `sed` | `SCRIPT [FILE ..]`, `-e SCRIPT ..`, `-f FILE ..` (the launcher turns the file into `-e`), `-n -E -r`; `{ }`, `d p q = h H g G x P l`, `a\`, `i\` and `c\` with their text, `#` comments, `#n` and `s/PATTERN/NEW/` with `g`, `p`, a number, `&`, `\1` to `\9`; in front `N`, `$`, `/PATTERN/`, two of them with a comma, `!` | full, from the text of the script to the output bytes | see below |
| `sort` | `-r -u -b -d -f -i -n -m -c -C -t -k` | full, stdout and stderr: ordered, and the same lines | no `-o`; `-n` knows no thousands separator (C locale); up to about 110,000 lines, then a clean stop with status 3 |
| `strings` | `-a -n -t` | full | the place is written without the padding of the GNU one |
| `tail` | `-n -c`, also `+N`, `-r`, `-f` | full | `-f` only on a pipe, where it does nothing (the launcher refuses the rest: nothing here waits); the GNU one has no `-r` |
| `tee` | `-a -i` | full | can't write files: an operand gives status 1 |
| `test`, `[` | strings (also `<` `>`), numbers, `!`, `( )` | full | up to 4 arguments, no questions about files, numbers below 2^40 |
| `tr` | `-c -C -d -s`, ranges, classes, escapes, `[=c=]`, `[c*n]`, `[c*]` | full | no diagnostics; a set up to 65536 long; GNU's extra checks of classes in SET2 are missing |
| `tsort` | `-w` | full | order differs from GNU; loops: one line on stderr for each |
| `unexpand` | `-a -t TABLIST` | full | as `expand` |
| `uniq` | `-c -d -u -f -s` | full | no output file |
| `uudecode` | | **partial**: gives back every input of `uuencode`, both formats | writes to stdout; what it does with damaged files is only fuzzed on good ones |
| `uuencode` | `-m` | full | stdin only, the mode is always 644 |
| `wc` | `-l -w -c -m`, `FILE ..` | full | `-m` is `-c`; a word is any run without white space (the GNU one wants a visible character) |

For all: options come before the operands, `--` ends them; if an option is given twice the last one counts; numbers from 2^40 on count as 2^40; `-` is a file name for stdin only where files are read. **Done by the launcher, not proved:** file operands for the tools that read stdin only (`asa cut expand fold iconv nl od sort strings tail tsort unexpand uniq uudecode uuencode`: the files are their stdin; `fold` runs once for each); a file that cannot be read is named on stderr, the others go on (`wc` and `head` get it as an empty name without bytes, so that they still count it) (status 1; 2 for `grep cmp diff sort awk patch`); a status other than 0 with nothing written gets one line on stderr; a first `--` of `basename dirname expr cat more` is dropped. A tool that must say why it stopped has `-- status: reason`: its last byte is the status and the byte before it says 1 if the output is a reason, which the launcher then writes to stderr, or 0; both bytes are part of the theorem; so far only `awk` uses it. With `-- status: both` (`cmp`) the output is stdout, a 0 byte, stderr and the status.

### Patterns (`grep`; the pieces `lib/Pat`, `lib/Read` are for `sed` and `awk` too)
* **What a pattern is and what it fits:** `Pat` and `Fits` in [proofs/Fits.lean](proofs/Fits.lean), 30 lines. **How a text is read as one:** `sign'` and `readPat` in [proofs/Reading.lean](proofs/Reading.lean): basic and extended ones of POSIX, and from GNU `\|`, `\+`, `\?`, `\w \W \s \S`, `\< \> \b \B`, `{,N}`.
* **No blow-up:** one pass over the line; each byte costs one visit to each part of the pattern, with `{m,n}` written out. A pattern that takes more than 65536 numbers then (`room`; a character takes 9) is refused, status 2. 1 MB of text: `error` 0.5 s, `[a-z]+ [0-9]{1,3} fox` 2 s, `((((a*)*)*)*)*b` on one line 1.4 s, `(a?){200}a{200}b` more than a minute. The time is measured, not proved.
* **Refused, status 2:** `\1` to `\9` (POSIX wants them in basic patterns; no pass of this kind can do them).
* **Other than GNU, where POSIX leaves it open:** `[:a:]` is a plain set, for GNU an error; with `-i`, `[_-a]` is allowed; `{1}a` in an extended pattern is `a`; `` \` `` and `\'` are plain characters.
* GNU grep is wrong in one place that the fuzzer met: `printf 'a\nb\n' | grep -c '[[.x.]]\|\(^b*\)\+'` says 1, both lines fit. And it needs more than 4 seconds for some short patterns such as `^\+**\??\){5}*?+++{2,5}` with -E; the fuzzer counts and skips those.

### `sed`
`tools/sed.lean` is the proved one, and everything below is about it. **In work: `sed2`** (`unproved/sed2.lean`, [proofs/Sed2Spec.lean](proofs/Sed2Spec.lean)), the same with more commands. **It has no proof yet:** `build.sh OUT` without names leaves it out, `prove.sh sed2` fails.
* **More in `sed2`:** `{ }`, `a c i y`, `n N`, `h H g G x`, `P D`, `:` `b t`, comments. Left out on purpose: `w`, `r`, `s///w` (a tool here opens no files of its own accord); `l` is not there yet.
* **Every stop of `sed2` says why** on stderr: status 1 for a wrong option or script, a label that is missing or there twice, a script of 1,000,000 bytes or more; 4 for a line of 2^38 bytes; 5 for 2^40 steps on one line. 2^40 steps would take hours (an estimate): only a build with a limit of 1000 was seen to stop. A line of about 2,000,000 bytes is too much for the memory that the program gets: "stopped", status 3; the specification does not say that.
* **`sed2`, only tested:** of 12,500 runs of the program 12,482 were compared with GNU sed, without a difference (in about one of eight both refuse the script); 17 loop for ever in both, 1 had a line that got too large. Of 3,000 runs of the specification 2,998 were compared, without a difference. GNU takes a label that is there twice, `sed2` does not.

**The proved `sed`:**
* **What a script means:** [proofs/SedSpec.lean](proofs/SedSpec.lean), 250 lines of short definitions: the first half reads a script, the second runs it (`Subst.on` is `s`, `Cmd.chosen` says for which lines a command is, `runLine` and `run` do the rest). `firstMatch_some` and `firstMatch_none` in [proofs/Reading.lean](proofs/Reading.lean) say that `s` takes the first match and the longest one that begins there.
* **Groups:** `\1` to `\9` in the new text are what the first to ninth `( )` of the pattern matched. The rule is the one of POSIX, in 50 lines at the start of [proofs/Groups.lean](proofs/Groups.lean): a pattern is a row of parts; the first part is as long as possible, then the second, and so on; of `p|q`, `p` counts if it can match; `p{2,3}` and `p*` are one part of the row and a row of rounds inside; the last round that a group took part in counts. `longest_right` says that a place is the longest possible one. A group that took no part gives nothing; a number without its group is refused.
  * **Other than GNU:** `echo bb | sed -E 's/((.|..))b?/<\1>/'` gives `<bb>` here (the first part takes all it can), GNU sed 4.9 gives `<b>`. In ordinary scripts there is no difference: the fuzzer compares those with GNU itself. For random patterns with groups in groups it asks a small model of the rule in Python and prints how often GNU differs: in 1 to 5 % of them.
  * **Time:** a second and third look at the match only, for the parts that contain the group. 1 MB of text: `s/\([a-z]*\) \([a-z]*\)/\2 \1/` 1.9 s, with `g` 8 s. A repetition with a group in it costs the square of the length: `s/\(.\)*/\1/` on one line of 4000 letters 10 s. `\(.*\)` does not. Measured, not proved.
  * Not as a part of a pattern (`\(a\)\1`), see above.
* **Not there, status 1:** `{ }`, `a b c D G h H i l n N P r t w x y`, comments, an empty pattern for "the last one", `-i -s -z -f`, GNU's `1~2`, `/a/I`, `addr,+N`.
* `\n \t \a \f \r \v` stand for one byte in patterns and new text. Another letter or digit behind a backslash in the new text is refused, and so are `\c \d \o \x` in a pattern. A pattern may stand between any two signs that are no letter, digit, blank or backslash; that sign behind a backslash is refused if it means something in patterns (`s|a\|b|x|`: GNU sed 4.9 takes a plain `|` there, for `s.a\.b.x.` any character).
* **Limits:** all patterns of a script together at most 65536 numbers (`room`), else status 1; a line that gets 2^38 bytes long ends it with status 4. A wrong script gives status 1 and no output. The launcher takes at most 1 MB of input.
* A file without a newline at its end gets one if another file follows; GNU leaves it away if nothing is printed after it.
* 1 MB of text: `s/a/b/` 0.3 s, `s/[a-z]*\/b/<&>/g` 0.9 s, `s/fox/cat/g;s/error/x/;/x/p` 1.3 s. Measured, not proved.
* **A class as the end of a range** (`[a-[=b=]]`) is refused by GNU; here (`grep` too) it is the letter.
* **Left out of the fuzzer, because glibc is wrong or alone there:** `echo abba | sed 's;.\(a\|^/\?\|\)\{,2\};X;'` finds nothing (GNU grep does); `^` and `$` match at a newline that `s` has put into the line, but `^` does not when the pattern begins with it; stacked repetitions (`a**`), `\{2\}` at the start, an open `)` or `{` with `-E`.

### `awk`
The language, the plan and what is missing: [AWK.md](AWK.md). 
* **What is proved** (`awk_correct`): output, status and reason are what `spec` says, for all programs, options and files, wrong ones too; or the program stops with status 2 and says `there is no room left for texts`.
* **What is not proved:** *when* it stops like that. A program that always does would satisfy the theorem too. That ordinary programs run is only tested: the fuzzer counts these stops and allows 2, and one more for every 1000 runs, and `room.py OUTDIR` runs 29 programs on inputs of up to 0.8 MB.
* **Limits:** 50,000 elements in all arrays together, each one looked for from the start (30,000 lines with 7919 different keys: 3.3 s); about 1,000,000 cells for all texts and fields alive at once, a cell for each byte and three for each field (there are two such halves; between lines what is still used moves into the other one); fields can be set up to `$65536`; 2^40 steps; about 1.4 MB of output, as for all tools here.
* 0.9 MB of text: `{ print $2 }` 0.34 s, `{ s += $3 }` 0.27 s, `{ $2 = NR } 1` 0.37 s, `/error/` 0.7 s, `{ gsub(/o/, "0") } 1` 1 s, `-F` with a pattern 1.2 s; 3,000,000 rounds of an empty loop 12 s. Measured, not proved.

### `diff`
* **What is proved** (`diff_correct`; the words in [proofs/DiffSpec.lean](proofs/DiffSpec.lean)): the output is the normal or the unified form of a list of steps, "this line stays" or "these lines go, those come". Its old side is the first file and its new side the second one, byte for byte, also without a newline at the end. No other list has fewer changed lines. The status is 0 exactly for equal files.
* **More than 2000 changed lines:** the output is still right, but not always shortest (6000 lines with every second one changed: 9910 against 5982). The table has a row for each changed line, 2 million numbers at the end, and that is what a buffer holds.
* **Other than GNU:** the headers of `-u` have no time of the file; binary files are treated as text (as with `-a`); two files only, no directories, no `-` for stdin; no `-b -i -w -B -c -e -r -y`.
* **How it is fuzzed:** GNU `patch` makes the second file of our output, there are not more changed lines than with `diff -d`, and where GNU changes the same lines the bytes are equal.
* 9000 lines with 60 changes 0.02 s, 6000 lines with half of them changed 0.23 s. Measured, not proved.

### `patch`
* **What is proved:** `patch_correct`, the output and the status are what `spec` in [proofs/PatchSpec.lean](proofs/PatchSpec.lean) says, for every file and every patch, broken ones too. And `patch_undoes_diff`: if `diff` (normal, `-u` or `-U N`) gave `out` for the files `a` and `b`, then `patch` gives `b` and status 0 for `a` and `out`. The one condition besides the usual sizes: no newline in the two file names, for they stand in the headers.
* **It does not guess.** A piece must fit exactly at the line it names: status 1 if not. A broken patch: status 2. In both cases there is no output. GNU's looks for another place, prints what it has, writes `.rej` files, and passes over what it can't read behind the last piece.
* File names inside the patch are not followed or looked at: the file is the one given as argument, and it is only read.
* Lines before the first piece are passed over (mail, `diff --git`), but none with `@`, `<` or `>` in front: that is what a piece with a damaged first line looks like. The last line of a patch must end with a newline.
* **Other than GNU:** where the lines will be in the result (`+3,5`) is not checked; less context behind a change than in front does not mean the end of the file; one file only, the result goes to stdout, so `-o -` must be given; no `-R -p -i -d -b -F`, no context diffs or `ed` scripts.
* **How it is fuzzed:** patches of GNU `diff`, 4 of 10 of them damaged, 3 of 10 for a file that has changed. Status 0: the bytes are GNU's. Status 1: GNU's fails too, or says that it moved a piece, or the patch was damaged, or a line without a newline is involved. Status 2: only for damaged patches and wrong options. So for damaged patches the choice between 1 and 2 rests on the spec alone.

The extra ones, each with a theorem: `upper`, `rot13` (twice gives the text back), `tr1 A B`, `bytesrev`, `glob PATTERN` (exactly the lines with a piece that fits; `*` and `?`).

## What is proved and what is not
* The theorems are about the tool's source, read as Lean. No `sorry`, only the three axioms of Lean; `prove.sh` checks both. That nano's compiled code computes the same is the compiler's theorem, which has conditions: enough memory, input up to 1 MiB, output below the buffer's capacity.
* A spec can be wrong too. So `fuzz.py --spec` runs the spec itself against the real program. `uudecode`, `echo`, `tsort` and `diff` have no spec that can be run.
* `Testing/trialexport/prove.sh check` ties nano's reading of a text to Lean's `m`. Run by hand on the first nine files on 2026-12-28, not on the tools that came later.
* `grep`'s theorem has one more condition: as many files as `filesFor` says, a name each, or stdin alone. The launcher finds them with C's getopt; that both agree is only fuzzed.
* **Not proved:** `cli_x86.c` (it builds the input block from arguments, files and stdin, and gives back output and status) and the run of the compiler itself.
* The proof work found one mistake that the fuzzer had not: `join -v 0` was taken as a plain `join`. **nano never gave a wrong result here, only refusals.**

## Limits
Arguments, files and stdin together up to 1 MiB, all read before anything is written (`yes | head` does not work). The output buffer is full above about 1.4 MB: status 3, nothing written.

What a header may say: `-- lib: A B` (pieces of `lib/`), `-- stdin: yes`, `-- files: 2` (the last two arguments are files), `all`, or `after e nvE..e:` (the operands are files, without the first one if the option `e` was not given; the last word is the list of options for C's getopt), `-- names: yes` (the program sees the file names too), `-- args: count` (the first byte is their number), `-- status: first` (the first output byte is the exit status) or `last`, `-- empty: 1` (status 1 if nothing comes out).

## What was missing while writing them
nano refuses each of these; Lean accepts all (each one tried on 2026-12-28 with the self-compiled compiler). "Helps": how many of the first 35 tools (without dd, gettext, more, ngettext, sed, tsort) would lose code or a workaround, counted in the sources with a small script, or by reading where it says less than 20.

| wanted | helps | instead |
|---|---|---|
| `match x with \| [] \| b :: t`, recursion on a list, `x.map f`, `x.filter p`, `x.foldl`, `x.reverse`, `x ++ y` | 33: all but `true`, `false` | loops over indexes i, e with a count (`Nat`); most lines of the proofs are about these indexes (`Seg`) |
| files put together from modules: `import`, `namespace`, dotted names | 32 use `lib/`, 22 of them the same option reader | `build.sh` pastes texts. All tools in one source file need every name renamed by a script |
| text: `"January"`, `'a'`, `'a'.toNat` | 27 | characters packed in hex numbers (`0x6e2d` is `-n`), and a loop that unpacks them |
| `def isUpper (b : UInt64) : Bool` | 20 | a function with 0 or 1, and `== 1` at each use; each needs a lemma |
| a function that builds a list and does not take the input: `dec k o` | 12 that use the number printer | the input goes along unused |
| `let o := if c then put o 1 else o2 ..` with a different start in each branch (`put [] 1` / `put [] 2`), and a function that returns one of two buffers | several, not counted | the whole rest of the program in both branches |
| read a list that was built: `rd o i`, `len o`, `second (first x)`; one buffer used twice | `sort`, `cut`, `tr`, and `split`-like tools; pipes inside one program | fixed cells in a buffer, copies, a second loop from the input. `sort` has its limit from this |
| `x.drop 1` or another part of the input as the input of a function | 33, `nanobox` most | every function takes where it starts and ends |
| a count for a loop other than a number or `len' x`: `len' x + 1`, `a.length * b.length` | `join`, `printf`, `tr`, `uniq` | larger counts than needed (65536), loops in loops |
| `(f k).2`, `max a b` | few, not counted | two functions, `if` |
| names: `given`, `One`, `compare` can't be a name of one's own (`given` is no word of Lean; nano says only "refused") | met three times | another name. **What hurt more: a refusal has no line and no reason**, only trying the definitions one after the other finds the place |
| arithmetic on `UInt8` | not counted | `UInt64` |

What tools need from outside, seen in the 155:

| missing in the launcher and the memory design | utilities that wait for it |
|---|---|
| directories, properties of files, creating, writing, renaming and removing files | 33: `ls cp mv rm mkdir ln chmod touch find du` .., the SCCS tools; also the rest of `tee`, `split`, `csplit`, `test -f`, `cmp -` |
| processes, signals, the time | 21: `date sleep env kill nice xargs time` .., `cal` without arguments |
| the state of the shell | 13: `cd read umask` .., they belong to `sh` |
| a terminal, network, printer | 11 |
| the system's and the user's names and limits | 5: `uname id logname getconf logger` |
| input in pieces, output before the end of the input, more than 1 MiB | no utility waits for it, but the 20 that read stdin are limited by it: `yes \| head`, `tail -f`, `sort` of a large file |
| messages on stderr | none, but all 35 are silent where the real one explains |

## One program with all tools
`nanobox` holds the machine code of the 48 tools side by side; C picks one. The same tools also run without an operating system, started by the firmware ([../uefi](../uefi/README.md)). As *one nano program with one theorem* it was tried: the 30 tools of that day with all names made different by a script are 151 functions, 122 KB of RISC-V code, compiled in 7 seconds. The compiler is no obstacle.
For a theorem two things are missing: a tool gets the block without the program's name, and "the input without its first word" can't be made and passed on (`x.drop k`); and the proofs would have to follow the renaming, for want of namespaces.

## Ranking: what to add first
1. **Lists as ordinary values** (match, a built list that can be read, a part of a list, functions that return a list without having the input). Rows 1, 5, 6, 7, 8: helps every tool, removes most of `lib/` and the largest part of the proofs, and is what `nanobox` with a theorem and pipes need. By far the most expensive one too: it is the question of memory.
2. **Modules or at least namespaces.** Row 2: 32 tools, and with it one `nanobox` in one source. No new meaning, only names; the check that the pasted text is the proved text would go away.
3. **Characters and strings as constants.** 27 tools. A literal is a number for the compiler; cheap, and the sources become readable.
4. **`Bool` as a type of functions and variables.** 20 tools; cheap: 0 and 1 exist already. Mostly there: `Bool`, `==` and enums are in the candidate `keep_round1_batch_enum` (7575fd14), structures in green (c134a4c6). Not tried on these tools.
5. **A refusal with a line and a reason.** Helps whoever writes the next tool at every step; no proof is touched if it is only the message.
6. **Writing and creating files, stderr, reading in pieces.** The next utilities of the list can't start without it. A way that leaves `Spec` and the compiler as they are: [REQUESTS.md](REQUESTS.md), a design, nothing of it is built.

For the first 35 the source is 1,230 lines for nano and the proofs are 6,700 lines, five to one. With point 1 many of the proofs would be a few lines, because the specs are already written with `map`, `filter` and `lines`.
