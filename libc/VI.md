<!-- SPDX-License-Identifier: GPL-2.0-only -->
# What `vi` needs from the system: the plan. Nothing of it is in the system.
The owner said yes to the plan (keys, a screen almost as large as the screen, waiting, one file for now). The sentences below are not yet read. Today a program reads and writes blocks, prints lines, starts programs. `vi` needs four things more. Each is a right that you type; without it the request is refused: `keys: screen: edit:notes.txt vi`. Later `vi notes.txt` could be a short form for which the system shows the rights and asks.

| | in one sentence | what a hostile program could do | what the sentence says against it |
|---|---|---|---|
| a. keys (`keys:`) | While it runs, a program that you gave the keys gets the keys that you press from then on; Ctrl-C is never given to it and always stops it. | ask for a password and keep it; not react to `:q` | only keys pressed while it runs, and only with `keys:`; keys typed ahead are thrown away at its start and end; Ctrl-C |
| b. screen (`screen:`) | It may fill a rectangle, all but one line of the screen, with letters in 16 colours, which the system draws; the one line belongs to the system and shows the rights. | draw a false prompt, a false `stopped`, a false password question | it cannot reach the system's line; only letters and colour numbers, no control sequences; **inside the rectangle nothing is to be believed** |
| c. waiting | A program may wait until a key is there or a time has passed, and is told which. | wait for ever; learn how long things take, and tell a later program by how it behaves | Ctrl-C; the time is coarse (50 ms); the 10 s count its running, not its waiting |
| d. one file (`edit:NAME`) | It is given the content of the ONE file named at its start, and may hand over its whole new content, as often as it likes; the system's file command puts it in the file's place. | save rubbish, save without being asked, save very often | it gets nothing else of the disk; no other file changes; each save is old or new as a whole, never half (`FILES.md`); the system's line says that it saved |

- `edit:` alone is enough for `vi`: no `r:` of the volume. With `r:` for the volume a hostile editor could read every file.
- The file may not exist yet: it is made at the first save.
- When the program ends, its rectangle is gone and the system draws its own text again.
- `keys:` together with `r:` and `w:` is allowed; the system's line shows all rights.
- No limit on the number of saves. A limit would protect against wear and nothing else: a full disk is refused by the file command.
- One process at a time: a save happens while the program is there. The system must run its file command with the program's memory kept. Whether today's system can do that I have not checked (for SANDBOX).
- Not promised: that the saved content is what you typed. Only the program knows that.

## The sentences: `VI.spec.diff`, for `spec/Sandbox.lean`
It compiles (with `check.sh` up to `Sandbox`); `spec/Sandbox.lean` goes from 64 lines to 122. `proofs/Confined.lean` does not compile after it (seen): nothing of the new claim is proved.

- `edit:` comes alone: a command with `edit:` and any `r:` or `w:` is refused, also through `start`. With `w:` a program could rewrite the table and read every file.
- Whether a save succeeds depends on the rest of the disk (full, damaged): the program learns one bit per save.
- Proposed: the limit on the disk is not asked about `edit:`; a path typed at the keyboard is the permission.
- Proposed: a byte that the font has no letter for is drawn as `?`.
