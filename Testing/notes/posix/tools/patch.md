# patch (XCU patch; XCU 1.4; XBD 12)
Theorem: `patch_correct`, `patch_undoes_diff`. Page read up to APPLICATION USAGE.

- DONE normal and unified input, found by itself; `-n`, `-u`; text before the first hunk skipped. `patch_correct`
- DONE `-o -` with a file operand (`-` is our only outfile).
- OPEN search for a place when the line numbers are off (previous offset, then both ways), context diffs also with 1, 2 lines of context dropped. `printf 'z\n' >f; cat f a | patch -o - ... ` fails with 1. middle
- OPEN `-c` copied context input. `diff -c a b | patch -o - a`. middle
- OPEN `-e` ed scripts. `diff -e a b | patch -o - a`. middle
- DONE `-R`: the patch is read from the new file to the old. `patch_correct`. Without -R a reversed patch is rejected; POSIX would ask the user (SYSTEM).
- OPEN `-N` and noticing an already applied patch. `patch -N -o - b < p`. It needs a trial pass that only answers fits / does not fit: nano cannot build a list, read it and go on (there is one output buffer and it cannot be shortened), so this is a second copy of the loop and of its proof. middle
- DONE `-l`: a run of blanks in the patch fits any run of blanks in the file; lines that stay are written as the file has them. `patch_correct`
- OPEN `-D define`. middle
- OPEN several patches for the file in one input. `cat p p | patch -o - a` must apply both (ours 1). middle
- OPEN all lines of a patch indented by the same blanks. `sed 's/^/  /' p | patch -o - a` (ours 2). small
- OPEN (launcher, SONNET-POSIX) `-i patchfile`. `patch -i p -o - a` (ours waits for stdin, then 2)
- SYSTEM changing the file itself; `-o outfile`; `-b`, `-r` and reject files; `-d`; `-p`, `Index:`, names from the patch; asking on the terminal; SCCS.
- OPEN 1.4 STDERR: a diagnostic for every error and failed hunk. A misplaced hunk is silent. small
- DONE status 0 / 1 (hunk does not fit) / >1.
- PURPOSE input up to 1 MiB; C locale.
