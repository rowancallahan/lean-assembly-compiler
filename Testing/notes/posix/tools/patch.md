# patch (XCU patch; XCU 1.4; XBD 12)
Theorem: `patch_correct`, `patch_undoes_diff`. Page read up to APPLICATION USAGE.

- DONE normal and unified input, found by itself; `-n`, `-u`; text before the first hunk skipped. `patch_correct`
- DONE `-o -` with a file operand (`-` is our only outfile).
- OPEN search for a place when the line numbers are off (previous offset, then both ways), context diffs also with 1, 2 lines of context dropped. `printf 'z\n' >f; cat f a | patch -o - ... ` fails with 1. middle
- DONE context input (`diff -c`, `-C N`), found by itself or with `-c`; `-R`, `-l`. `patch_correct`. GNU calls some `-C0` patches mangled that we apply. 
  * A piece whose two blocks disagree is broken, status 2, nothing written: other lines stay in one than in the other, or a `!` of one has no place in the other (`patch_piece_agrees`).
  * Damaged context patches that we apply and GNU refuses (about 1 in 1000 fuzz runs, counted and printed). Looked at 48 from 40,000 runs: 37 had the pieces untouched (damage in the file heads only; GNU fails on the `-C0` form). In 11 a piece was changed and the blocks still agree: two changed lines of one block swapped (7), the text of a changed line altered (2), a `\ No newline` line gone (1), `!` turned into `+` in a group that keeps another `!` (1). The file is still matched line for line. Kept.
  * On damaged context patches the fuzzer compares no output; each disagreement is counted.
- OPEN `-e` ed scripts (`diff -e a b | patch -o - a`): commands run from the bottom up, a new proved loop for a form little used as a patch.
- DONE `-R`: the patch is read from the new file to the old. `patch_correct`. Without -R a reversed patch is rejected; POSIX would ask the user (SYSTEM).
- OPEN `-N` and noticing an already applied patch. `patch -N -o - b < p`. It needs a trial pass that only answers fits / does not fit: nano cannot build a list, read it and go on (there is one output buffer and it cannot be shortened), so this is a second copy of the loop and of its proof. middle
- DONE `-l`: a run of blanks in the patch fits any run of blanks in the file; lines that stay are written as the file has them. `patch_correct`
- OPEN `-D define`. middle
- OPEN several patches for the same file in one input (`cat p p | patch -o - a`): the second reads the output of the first, a new proved loop.
- OPEN all lines of a patch indented by the same blanks. `sed 's/^/  /' p | patch -o - a` (ours 2). small
- DONE (launcher, not proved) `-i patchfile`: the file becomes stdin.
- DONE (launcher, not proved) a text for several files, unified form, as `git diff` and `diff -ruN` write it: `patch [-pN] [-lRsu] [-i p]` without `-o` and a file operand. The text is cut at the `---`/`+++` heads, the proved code is run once per file, nothing is written unless every part fits. New and removed files (`/dev/null`, or `diff -N`'s date of 1970). Refused: normal and context form (no names / not read), renames, mode changes, empty and binary files, two parts for one file, names from the root or with `..`, a symbolic link anywhere on the way (GNU allows a linked directory that stays inside; we do not). A changed file is written beside and renamed over, so a hard link is not written through. Unlike GNU nothing is written when one hunk fails, and there are no reject files. `patchtree.py`
- DONE (launcher, not proved) `patch FILE < p`: the file is changed, by the proved code run with `-o -`; only if it answers 0.
- SYSTEM `-o outfile`; `-b`, `-r` and reject files; `-d`; `Index:`; asking on the terminal; SCCS.
- DONE (launcher) STDERR: one line for a failed hunk and for a wrong option or patch. Which hunk is not said.
- DONE status 0 / 1 (hunk does not fit) / >1.
- PURPOSE input up to 1 MiB; C locale.
