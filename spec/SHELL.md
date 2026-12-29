<!-- SPDX-License-Identifier: GPL-2.0-only -->
# A language for the prompt: draft
**Nothing uses it yet.** `Shell.lean` (260 lines) says which lines are accepted and what they do; no program follows it, and nothing about it is proved but that it always ends (Lean accepts no other definition). The owner decides before anything of it goes into `Session.lean`.

**The rule:** what is accepted does the same as in bash, as far as the shell goes: words, quotes, order, status, which tools run with which words and which input. Everything else is refused with a reason, before anything runs. What the *tools* do is not bash's; see (c).

**A file never runs.** Scripts are typed. There is no `eval`, no `source`, no `$(..)`; the name of a tool has to stand in the typed text, never in a variable or a pattern. So no byte of a file, and no name in a directory, can become a command. A name that a `*` found is always one word and is not read again. **But it can become an option**, as in bash: see (d).

    for f in *.TXT; do if grep -q rent "$f"; then echo "$f"; wc < "$f"; fi; done
    x=NOTES; cat "$x/A.TXT" | head -n 3 && echo ok || echo "status $?"

**Tested, not proved** (`test/shell.py`): random scripts against bash 5.2.21, two of three hostile. The same tools, words, inputs, order and last status; where a line more is wanted, bash does not accept the text either; 94 texts that must be refused, 19 that want a line more, 18 that must go. `test/faults_shell.sh` plants 21 mistakes; each is noticed. They found three mistakes of the draft while it was written: `in""` was taken for `in`; `<<` was refused too late; a check did nothing.
bash is run with `LC_ALL=C` and without its interactive parts (history, comments).

## (a) What is in, what is not
**Smoosh: open.** This table should name Smoosh's construct for each line. The session that wrote this had no permission to read its repository. So nothing here is taken from it: the draft is written from the standard (POSIX, "Shell Command Language") as the writer knows it, not copied from it and not compared with its text line by line.

| in bash | here |
|---|---|
| words, blanks; `'..'`; `"$x"`, `"${x}"`, `"$?"` inside of `".."` | the same |
| `$x` without quotes, `$(..)`, `` `..` ``, `$((..))`, `$1`, `${x:-a}`, `$'..'` | refused: without quotes the value would be cut into words and looked at for `*` |
| `\` | refused outside of `'..'` |
| `*`, `?` | the same, in words and in `for`; refused if a `/` or a variable stands behind it in the word, and after `<` |
| `[ab]`, `{a,b}`, `~`, `#`, `!`, `(`, `)` | refused outside of `'..'`, at any place in a word, so also `x=~` and `x=a:~`, where bash puts the home directory (in `".."` all but `!` are letters) |
| `a \| b`, `a; b`, new line, `a && b`, `a \|\| b` | the same; `&&` and `\|\|` bind alike, from the left |
| `a < FILE` | the same, once for each tool |
| `>`, `>>`, `<<`, `<<<`, `2>`, `\|&`, `&` | refused: nothing is written, nothing runs beside |
| `x=word` | the same, alone; `x=1 tool` is refused, also `x=1 \| tool`. Names in small letters: bash itself uses `PATH`, `IFS`, `HOME` .. |
| `if .. then .. elif .. else .. fi`, `for x in .. do .. done` | the same, but not inside a pipeline and not with `<` |
| `for x; do`, `while`, `until`, `case`, `select`, `function`, `( )`, `{ }`, `time`, `[[ ]]` | refused. Without `while` every script ends |
| a tool that there is not | refused before anything runs; bash runs the rest and says 127 |
| a variable that nothing sets | refused before anything runs, if no line sets it; otherwise empty, as in bash |

## (b) Where the standard and bash differ inside our part
**Smoosh's column is open**, as above. bash's was tried; the standard's is from memory.

| | POSIX | bash | here |
|---|---|---|---|
| a pattern that fits nothing | stays as it is | the same, unless an option is set | the same |
| the order of the names | that of the language that is set | the same | the order of the bytes |
| does `.*` find `.` and `..` | allowed | not since 5.2 | no |
| `?` and a letter of more than one byte | one letter | one letter, in UTF-8 | one byte. Such names cannot be typed here |
| a pattern after `<` | not in scripts | yes, if one name fits | refused |
| the file after `<` is not there | a status that is not 0 | 1; the tool does not run, the rest goes on | the same |
| a directory after `<` | not said | is opened, and the tool fails | as a file that is not there |
| `x=1` in a pipeline: is it kept | left open | no | refused |
| `!` in `".."` | a letter | the history, when typed at its prompt | refused |
| `{a,b}` | letters | several words | refused |
| the parts of a pipeline | at the same time | the same | one after the other. The tools are functions of their input, so nobody can tell |

## (c) What would change in `Session.lean`
1. `parse` becomes `Shell.read`, `run` becomes `Shell.run`. The state of a session gets the variables, the last status, and the lines typed so far while something is open. An open line is marked: the next line is typed under another mark than a new one.
2. **Each pipeline that ran gets a line of its own above its output**: the words as they were in the end, in quotes where needed, and the status if it is not 0. It has its own bar at the edge, which no file can draw. This is also what keeps the theorem `neighbours` true: two outputs under one typed line would otherwise stand next to each other without a mark, the flaw that the pager had. It could be left out for a line with one pipeline whose words are as they were typed.
3. Letters that mean something new. Today all but `| < '` and blanks are letters; after it `* ? " $ ; & > # ~ ! ( ) [ ] { }` and the two slanted ones are not. `grep *` is another command then.
4. Today a mistake (a file that is not there, a tool without input) ends the line, and only the message is shown. In bash the rest goes on, with status 1. So each `Ran` needs its message.
5. The shorthands stay outside of bash: `ls`, `find`, `du`, `help`, and that the last word of the first tool is its file (`grep rent a.txt`). They would work on the words after `*`. **Here it does not fit:** `grep rent *.TXT` searches all files in bash; here it would take the last name as the file and the others as words, and fail. Either `grep` and the others learn to take several files, or it is refused.
6. The page: which output do Ctrl-F and Ctrl-B turn, if a line gives several? The simplest: the last one, as today; each of the others is cut to a page, and says how much is missing.
7. `step`: a program without a stack has to read nested `if` and `for`. Its proof is the largest part of the work. Not estimated yet.

## (d) For the owner to decide
- **A limit for the number of tools that run.** Every script ends, but `for x in *; do for y in *; do for z in *; ..` in a directory of 1000 names starts a thousand million tools. Proposal: after 100 the script stops and says so.
- **A file whose name is an option.** `grep rent *` with a file called `-F` in the directory: `grep` takes the name for its option. So whoever names the files changes what a tool does; the same with `"$f"` in a `for` over `*`. bash does the same, so the rule "as in bash" does not help. On our disks it is narrow today: names are shown in capitals, and the only option of our tools in capitals is `-F` of `grep`; any other such name makes the tool fail. An option in capitals more, and it is wider.
  Proposal: when a `*` finds a name that begins with `-` and nothing stands in front of it, the script stops, with a message that says to write `/*` (with several disks `1:/*`). Not `./*`, as one would in bash: our paths do not know `.`. That covers `"$f"` too, because a name gets into a variable only through a `*`; and `x=-n; head "$x" 3`, where the option is typed, still works.
  With it, what runs is still the same as in bash up to the stop, and nothing runs after it: as with the limit of 100. The other way, that tools take options only from words typed as they are, would do something else than bash without a word, and each tool would have to know where its words come from.
- Refusing a tool or a variable that is not known before anything runs: safer than bash, and different from it.
- Point (c) 5, `grep rent *.TXT`.
- Whether the line for each pipeline is always shown, or only where it says something new.
