<!-- SPDX-License-Identifier: GPL-2.0-only -->
# A language for the prompt: draft
**The screen does not use it yet.** `Shell.lean` (319 lines) says which lines are accepted and what they do. The owner accepted it on 2026-12-30, with the points under (d). They are in it now; the owner has not seen that text yet.

**Proved** so far:
- `Shell.file_never_runs` (`proofs/Never.lean`): whatever is on the disks, in the names there and in what the tools give, each tool that runs is one of ours, and its name stands in the typed text, letter next to letter, quotes left out. About the draft, not yet about a program.
- `Parse.parse_eq` (`proofs/ParseMeets.lean`): the first program, `nano/parse.lean`, answers what `Shell.read` says: the command as a row of bytes (`ShellTape.lean`), or the reason why it is refused, or that a line more is wanted. For texts of printable letters and new lines, up to 2^28 bytes with the names of tools and variables. That the row can be read back in one way only is not proved yet; it has to be when `step` follows it.
- `Glob.glob_eq` (`proofs/GlobMeets.lean`): the second program, `nano/glob.lean`, gives for every pattern and every text of a directory the names that `Glob.spec` says, or says that there is none, or that one begins with `-`. Put in order by `sort` they are those of `Shell.found` (`Script.found_eq`). A long pattern with many `*` takes no longer than its length times that of the names, not a power of it.
- `Script.shell_eq` (`proofs/ShellLine.lean`): the third program, `nano/next/shell.lean`. For each typed line, behind the lines that wait: it says that a line more is wanted, or the script comes to its end, with the variables, the status, the reason to stop and the pipelines, in this order, that `Shell.step` says. It never gets stuck, and at each pipeline the row of words is the one of the specification. About its Lean source, not yet its machine code. **Assumed there** (`Hears`, `Fair`): `drive` hands on what is asked for; `call` gives what `Shell.pipe` says; a directory's text has typed letters only; no path has a new line in it. The first two are what the theorems about `drive` and `call` will have to say.
- `Call.call_all` (`proofs/CallAll.lean`): the fourth program, `nano/next/call.lean`, **for every pipeline of the 43 tools of the image**, with any words, each also with `< FILE`. Whatever its files and tools give, it ends with the status, the output, the messages and the work that `Shell.pipe` says; or it says "too much work", exactly when that is more than what is left. If a disk was taken out on the way, there is only this message, or "too much work". Each record that it gives stays inside its places; each program that it starts is one that a tool of the pipeline names, whatever the bytes of the files are (`Own`). About its Lean source. **Assumed there** (`Hears`, `Right`): `drive` brings what is at the path and leaves the places of `call` alone, nothing is found at a path of more than 254 bytes, and the programs give what they give as Lean functions. For `diff` and `tsort` "the output of the specification" is what the program itself gives; what holds for that has a theorem of its own.
- `Show.step_sound` (`proofs/ShowTold.lean`; from `step_all`, `proofs/ShowAll.lean`): the first program, `nano/next/step.lean`. From every state that belongs to a session, for every key: it wants the next key, and the last bytes of its answer are the rows of the picture that `Prompt.press` says; or it asks for the last output, for another page; or, after Enter alone, it hands the typed line to `shell`. After what it hears then (each pipeline with its words, status, messages and output, in the order of the specification, and the end) the picture is again the one of `Prompt.press`: each output stands below the line that says which command gave it, and nothing else is there. The first picture: `begins`. Five wrong pictures for which the conclusion is false: `ends_bite`. Ctrl-C: `shell` forgets the lines that wait and gives no reason (`Script.forget_eq`). About the Lean source of `step`, for 45 to 253 columns, at least 6 rows, and rows of at most 60,000 bytes together. **Assumed there** (`Plain`): nothing is found at a path of more than 254 bytes, and the list of a directory has no control byte. **Not in it**: that `drive` and `pixels` bring these rows to the screen; that `shell` and `call` tell `step` just what the specification says is `shell_eq` and `call_all`, but the three theorems are not joined into one yet; and a disk that is taken out under a pipeline (the specification of the session has none).
- What the proof of `step` found: the line that says what ran was cut off if a command had thousands of words of one letter (`echo * * * ..`). `test/screens.py` tries it now.
- Two things in the specification were made to say what the program does, where nobody is likely to see it: a tool that wants exactly two files says so before it says that there are more than 250; and should a tool that is tried on nothing give more than 900,000 bytes, that is said, and no file is read. No tool is known to do that; it is not proved that none does.
- Every script ends: Lean accepts no other definition.

**New in the draft:** commands may stand 4,000 deep in or behind each other, then the text is `too long`. A number was needed because `parse` calls itself and its stack must have an end. What building it takes: `SHELL_ESTIMATE.md`.

**The rule:** what is accepted does the same as in bash, as far as the shell goes: words, quotes, order, status, which tools run with which words and which input. Everything else is refused with a reason, before anything runs. What the *tools* do is not bash's; see (c).

**A file never runs.** Scripts are typed. There is no `eval`, no `source`, no `$(..)`; the name of a tool has to stand in the typed text, never in a variable or a pattern. So no byte of a file, and no name in a directory, can become a command. A name that a `*` found is always one word and is not read again. **But it can become an option**, as in bash: see (d).

    for f in *.TXT; do if grep -q rent "$f"; then echo "$f"; wc < "$f"; fi; done
    x=NOTES; cat "$x/A.TXT" | head -n 3 && echo ok || echo "status $?"

**Tested, not proved** (`test/shell.py`): random scripts against bash 5.2.21, two of three hostile. The same tools, words, inputs, order and last status; a script that a limit stops has done until then what bash does; where a line more is wanted, bash does not accept the text either; fixed texts that must be refused, that want a line more, that must go, and that must be stopped, each limit at least once. `test/faults_shell.sh` plants mistakes; each must be noticed. They found three mistakes of the draft while it was written: `in""` was taken for `in`; `<<` was refused too late; a check did nothing. Smoosh showed a fourth, see (e).
bash is run with `LC_ALL=C` and without its interactive parts (history, comments).

## The programs, not in the image yet
`nano/next/`: `shell` follows the tape, `call` runs the tools of a pipeline, `step` has the keys and the picture, `drive` finds paths on the disks and draws. `call` has one table with a line for each tool: whether its files are one input or have a run each, where its status stands, its options. The first three speak with the base in its own records, so that `drive` does not know what a tool is, and the base stays as it is, but for the places in the memory: a program of the new nano can give up to an eighth of its work memory, and the place for it is large enough now.
**Tested, not proved** (`test/screens.py`): random sessions, two of three hostile, all compiled programs with the real base under Linux against `Prompt.lean`: 1000 sessions, 259,150 pictures, one after each key, and each of the limits with one more. None differs; two sessions were too slow for the specification to be run. `test/faults_next.sh`: 60 planted mistakes, each noticed. `test/screens_qemu.py`: the same on a machine in QEMU, with one and two disks made to deceive.

## (a) What is in, what is not
**Smoosh** is a formal description of the POSIX shell by Michael Greenberg, in Lem, which can also be run. The last column names its construct (`src/*.lem` at commit cc67dbe6a4953e51431997eac025b5e3f46c3d2d). It was read, not run. Nothing of its text is in our files; the draft was there before, written from the standard (POSIX, "Shell Command Language") as the writer knows it. How the two differ is in (e).

| in bash | here | in Smoosh |
|---|---|---|
| words, blanks; `'..'`; `"$x"`, `"${x}"`, `"$?"` inside of `".."` | the same | `S`, `F`, `K (Quote ..)`; `Param x Normal` |
| `$x` without quotes, `$(..)`, `` `..` ``, `$((..))`, `$1`, `${x:-a}`, `$'..'` | refused: without quotes the value would be cut into words and looked at for `*` | `Param` unquoted, `Backtick`, `Arith`, `Default` ..; then `field_splitting` |
| `\` | refused outside of `'..'` | `Escape` |
| `*`, `?` | the same, in words and in `for`; refused if a `/` or a variable stands behind it in the word, and after `<` | `pathname_expansion`, `match_path` |
| `[ab]`, `{a,b}`, `~`, `#`, `!`, `(`, `)` | refused outside of `'..'`, at any place in a word, so also `x=~` and `x=a:~`, where bash puts the home directory (in `".."` all but `!` are letters) | `Bracket`, `Tilde`, `Not`, `Subshell`; `{a,b}` are letters |
| `a \| b`, `a; b`, new line, `a && b`, `a \|\| b` | the same; `&&` and `\|\|` bind alike, from the left | `Pipe`, `Semi`, `And`, `Or` |
| `a < FILE` | the same, once for each tool | `RFile From` |
| `>`, `>>`, `<<`, `<<<`, `2>`, `\|&`, `&` | refused: nothing is written, nothing runs beside | `RFile To` .., `RHeredoc`, `RDup`, `Background`; `<<<` and `\|&` are not in the standard |
| `x=word` | the same, alone; `x=1 tool` is refused, also `x=1 \| tool`. Names in small letters: bash itself uses `PATH`, `IFS`, `HOME` .. | `Command` with `assigns` and no words |
| `if .. then .. elif .. else .. fi`, `for x in .. do .. done` | the same, but not inside a pipeline and not with `<` | `If`, `For` |
| `for x; do`, `while`, `until`, `case`, `select`, `function`, `( )`, `{ }`, `time`, `[[ ]]` | refused. Without `while` every script ends | `While`, `Case`, `Defun`, `Subshell` |
| a tool that there is not | refused before anything runs; bash runs the rest and says 127 | status 127, the rest goes on |
| a variable that nothing sets | refused before anything runs, if no line sets it; otherwise empty, as in bash | empty, unless `set -u` |

## (b) Where the standard and bash differ inside our part
bash's column was tried; Smoosh's was read in its text; the standard's is from memory.

| | POSIX | bash | here | Smoosh |
|---|---|---|---|---|
| a pattern that fits nothing | stays as it is | the same, unless an option is set | the same | stays as it is |
| the order of the names | that of the language that is set | the same | the order of the bytes | the order of the bytes |
| does `.*` find `.` and `..` | allowed | not since 5.2 | no | yes, both |
| `?` and a letter of more than one byte | one letter | one letter, in UTF-8 | one byte. Such names cannot be typed here | one byte |
| a pattern after `<` | not in scripts | yes, if one name fits | refused | as bash, at a prompt; not in scripts |
| the file after `<` is not there | a status that is not 0 | 1; the tool does not run, the rest goes on | the same | 1, the same |
| a directory after `<` | not said | is opened, and the tool fails | as a file that is not there | is opened, as in bash |
| `x=1` in a pipeline: is it kept | left open | no | refused | no: each part is a process of its own |
| `!` in `".."` | a letter | the history, when typed at its prompt | refused | a letter |
| `{a,b}` | letters | several words | refused | letters |
| the parts of a pipeline | at the same time | the same | one after the other. The tools are functions of their input, so nobody can tell | at the same time; it waits for the last one |

## (c) What would change in `Session.lean`
1. `parse` becomes `Shell.read`, `run` becomes `Shell.run`. The state of a session gets the variables, the last status, and the lines typed so far while something is open. An open line is marked: the next line is typed under another mark than a new one.
2. **Each pipeline that ran gets a line of its own above its output**: the words as they were in the end, in quotes where needed, and the status if it is not 0. It has its own bar at the edge, which no file can draw. This is also what keeps the theorem `neighbours` true: two outputs under one typed line would otherwise stand next to each other without a mark, the flaw that the pager had. It could be left out for a line with one pipeline whose words are as they were typed.
3. Letters that mean something new. Today all but `| < '` and blanks are letters; after it `* ? " $ ; & > # ~ ! ( ) [ ] { }` and the two slanted ones are not. `grep *` is another command then.
4. Today a mistake (a file that is not there, a tool without input) ends the line, and only the message is shown. In bash the rest goes on, with status 1. So each `Ran` needs its message.
5. The shorthands stay outside of bash: `ls`, `find`, `du`, `help`, and that the last word of the first tool is its file (`grep rent a.txt`). They would work on the words after `*`. **Here it does not fit:** `grep rent *.TXT` searches all files in bash; here it would take the last name as the file and the others as words, and fail. Either `grep` and the others learn to take several files, or it is refused.
6. The page: which output do Ctrl-F and Ctrl-B turn, if a line gives several? The simplest: the last one, as today; each of the others is cut to a page, and says how much is missing.
7. `step`: a program without a stack has to read nested `if` and `for`. Its proof is the largest part of the work. Not estimated yet.

## (d) Decided by the owner, 2026-12-30
Accepted as suggested. How the draft now says them, and what had to be chosen for it (**chosen**), is below; the review is still to come.
1. **At most 1,000 tools run for one script**, then it stops and says so. Every script ends without it too, but `for x in *; do for y in *; do for z in *; ..` in a directory of 1000 names would start a thousand million.
2. **A file whose name is an option.** With a file called `-F` in the directory, `grep rent *` takes its name for an option, in bash too: whoever names the files changes what a tool does. So: when a `*` or `?` finds a name that begins with `-` and nothing stands in front of it, the script stops, and the message says to write `/*` (with several disks `1:/*`). Not `./*`: our paths do not know `.`. That covers `"$f"` too, because a name gets into a variable only through a `*`. `x=-n; head "$x" 3`, where the option is typed, still works. What ran before the stop is the same as in bash.
3. **A tool or a variable that is not known** is refused before anything runs.
4. **`grep` takes several files**, also `wc`, `cat`, `head`, `tail` and the others where bash's tool does; the output is as the real tool gives it, with its file names. This replaces (c) 5.
5. **The line that says which command gave which output** is always shown.
6. **`$?` is 2 after a line that is refused.**
7. **A name with a mark** is typed in `'..'` here, `cat 'M\x9aLLER.TXT'`, because a `\` outside of quotes is refused. What a `*` finds needs no quotes.

8. **A limit for the work of a whole script**, about 30 seconds on a slow disk, counted in something that does not depend on the machine; and **60,000 bytes** for the text, the variables and the names that a `*` finds. Both are defaults, one constant each. `parse` can make up to twice as many bytes as were typed (30,000 words of one letter: 90,007).

### How the draft says it
- **A stop.** `run` gives the new state, or a reason and the state so far: what the script did before stays, the status is 2, nothing behind it runs. **Chosen:** if a limit is met inside of a pipeline, that whole pipeline gives nothing, also not its first tools.
- **1,000 tools:** counted when a pipeline begins, all its tools at once.
- **A name with `-`:** the whole found word must begin with it. So `d/*` may find `d/-F`. **Chosen:** also `-*`, where the `-` was typed, stops when it finds a name. The message does not show the name, because it comes from the disk.
- **60,000 bytes** (`room`), each for itself: the text of a script; the words of one pipeline or one `for`, each with one byte more; the words of all `for`s that are open; all variables with their names.
- **The work** (`mostWork`, 2^26): a tool counts 65,536, its input and its output; a file that is read 65,536 more, and each byte 8 more; a word with `*` 65,536 and the names in the directory; `x=word` 1,000 and the bytes of all variables, because all are copied then; each round of a `for` that too, and the script and the words that are held. A loop can also go round without any tool; so a loop over many words costs the square of their length: about 2,000 names go through, if nothing else is done. **Measured** on 2026-12-30, with today's screen and its programs, in QEMU without KVM (each instruction is translated; the disk is read through the firmware), a file of 787,890 bytes: 2^26 is 11 s (a pipe of four `cat`), 18 s (`cat`), 22 s (`cksum`, `wc`), 28 s (`grep`), 37 s (`sha256sum`, `cut`), 39 s (`sort`), 19 s (small inputs). Reading the file took 2.2 s of each. A real machine was not measured; it should be faster. Not measured: loops without a tool, because the program for them does not exist. The first draft had 2^28 and counted all bytes alike: that was 4 to 20 minutes.
- **Messages:** each pipeline keeps the messages of all its tools. A file after `<` that is not there gives one, and status 1.
- **Several files** are a matter of what a tool does with its words, so nothing in `Shell.lean` speaks of them. `Operands.lean` has the table: which words of which tool are files, and whether they are one input, or the tool runs for each, with a title (`head`, `tail`), a name (`cksum`, `sha256sum`) or a sum (`wc`). `test/operands.py` tries it with nano's tools against the real ones: the same bytes and the same status, also with files that are not there. Refused: a file name that begins with `-` (so also `-` for the input; write `/-NAME`, or `< FILE`), a second file for `uniq`, more than 250 words for one tool, more than 900,000 bytes for one run of a tool. Different: GNU's `od` prints zeros for the bytes behind a missing file; ours prints the bytes. A shorthand goes: `dd` and `tr` take no file, as in bash. `grep`, `sed`, `diff`, `patch`, `comm`, `join`, `paste`, `tr`, `printf` and `tsort` come from nano's branch keep_round1_tools (`spec/more.sh`), each with its theorem. Options stand in front of the pattern and the files; behind them GNU's tools still take them, here they are files. If a file for `grep` or `sed` is not there, it goes on with the others, status 2. **A mistake of ours, repaired:** in `grep -e x NIX -v B` the name `-v` behind a file that is not there slid into the place of an option, and `grep` gave no line of `B`; GNU's takes `-v` for an option there anyway. `paste` takes exactly two files. `diff` may show another way than GNU's, never a longer one than nano's theorem says; `sed` ends a file that has no newline at its end with one, if another file follows. `patch` and `uuencode` were not tried against real ones with files here.
- **One of several files is not there**, `cat a nix b`: as in bash, the others are shown, and the status is that of the real tool (`cat` 1, `grep` 2). A message says which file: `nix: there is no such file`. bash writes it to the same screen as the text, so there a file can contain such a line and nobody can tell. **Here it cannot be imitated:** a message is a line of its own with a red bar at the edge. The bar is drawn by the screen's program from what `step` says the line is, and no byte of a file or of a name can ask for a colour. The name in the message is the typed word, or one that a `*` found; its bytes are shown with the same marks as any text.
- **`printf`** writes its format again for each argument, so 60,000 bytes of words could give 900 million bytes. Its words may have 1,000 bytes together, else a message and status 2. (nano's `printf` also cannot say how long its lists get without such a bound.)

Both were decided by the coordinator on 2026-12-30, the owner can change them.

### On the screen
`Prompt.lean` says what is shown; it was written after the owner's points and is to be read by them. `test/prompt.py`: 8000 whole scripts, with these tools on a directory, give the output and the status of bash with the real tools (one difference more: behind `wc < FILE` GNU's columns are narrower). An example, made by the specification itself; in front of each line stands its bar, which is not in this text:

    for f in *.TXT; do
    if grep -q rent "$f"; then wc < "$f"; fi; done
    grep -q rent A.TXT   status 1
    grep -q rent NOTES.TXT
    wc < NOTES.TXT
          2       6      26
    grep -q rent RENT.TXT
    wc < RENT.TXT
          2       6      29
    grep rent *.TXT NIX.TXT | sed 's/rent/RENT/'
    grep rent A.TXT NOTES.TXT RENT.TXT NIX.TXT | sed s/rent/RENT/
    NOTES.TXT:the RENT is late
    RENT.TXT:May: RENT 700
    RENT.TXT:June: RENT 720
    NIX.TXT: not there, there twice, damaged or slow; several disks: 1:/PATH

Chosen for it, the owner can change each:
- **A script over several lines:** a line behind which it goes on gets a bar of its own. **Ctrl-C** forgets what was begun, and the line; without it an open quote could not be left.
- Every pipeline has its line, also one without output, and also the `grep -q` of an `if`. In a long loop that is much; but an output without its command could be taken for another one's.
- Each output is cut to one page; Ctrl-F and Ctrl-B turn the last one only.
- A typed line still has at most 200 letters, a script 60,000 bytes.
- **Small letters and capitals:** `*.txt` finds `A.TXT`, and shows it as it stands on the disk. This is a **difference to bash**, which tells them apart also where the disk does not. FAT does not, and `cat a.txt` finds `A.TXT` too; if `*.txt` found nothing, one would believe that there is no such file.
- A pattern that finds nothing stays as it is, as in bash, and the tool gets it as a name: `cat *.nix` says in red `*.nix: not there, ..`. So the pattern is named.
- `ls`, `find`, `du` and `help` are ours, not bash's.

## (e) Compared with Smoosh
Read at the commit named in (a), and compared for: the order of expansion, quotes, cutting into fields, `;`, pipes, `&&`, `||`, `if`, `for`, `<`, status. By reading, by one session; not a proof, and Smoosh was not run.

**A mistake of ours, repaired:** a line without a command set `$?` to 0. In Smoosh (`ParseNull`) nothing happens then, so `false`, an empty line, `echo "$?"` gives 1; bash and dash do the same. Our test could not see it, because each script was one line and began with status 0. Now each begins with status 3, and there is a planted mistake for it.

**The same**, for all that the draft accepts:
- *Order:* first all words of a tool, from the left; then the file after `<`; then the tool runs. So a file that is not there does not keep a `*` from being looked up. Smoosh: `CommandExpArgs`, `CommandExpRedirs`, `CommandReady`.
- *Fields:* only what comes out of an expansion without quotes is cut, and the draft accepts none. So one typed word stays one word, `""` is one empty word, and only `*` and `?` make several.
- *Quotes:* what stood in quotes, and what came out of `"$x"`, is never a pattern (`escape_patterns`). A name that is found is not read again.
- *`x=word`:* neither cut nor looked at for `*`; the status is 0 afterwards.
- *Status:* a pipeline has that of its last tool; `$?` in each part is the one from before the pipeline; `&&` and `||` that skip keep the status; `if` without a true condition and without `else` gives 0; `for` over nothing gives 0, else the last one of its body. The words of `for` are expanded once, before the first round.

**Different, and wanted:**
- All that is refused, in (a). Smoosh follows the standard as a whole; we take a part and refuse the rest before anything runs.
- A tool that there is not, and a variable that nothing sets.
- `.*` does not find `.` and `..`: our paths do not know them.
- A pattern after `<` is refused.
- A directory after `<` counts as a file that is not there. In Smoosh and bash it is opened, and reading fails in the tool; the status is that of the tool then.
- The first tool of a pipeline without `<` has no input. In Smoosh it reads what is typed.
- There are no signals, no jobs and no processes. The parts of a pipeline are functions, so their order cannot be seen.
- A new line between `for x` and `in`, which the standard allows, is refused.

**`$?` after a line that is refused** is 2, as in Smoosh and bash after a line that cannot be read; so it never speaks of a line before the refused one. It is also 2 for what bash would run and we refuse. Tested: where bash cannot read a refused line either, it has the same status, and at its prompt the next line sees it.
