<!-- SPDX-License-Identifier: GPL-2.0-only -->
# What `vi` needs from the system: a proposal. Nothing of it is built.
Today a program reads and writes blocks, prints lines, starts programs. `vi` needs four things more. Each is a right that you type; without it the request is refused. The letters and examples are only suggestions: `k: screen: edit:notes.txt vi`.

| | in one sentence | what a hostile program could do | what the sentence says against it |
|---|---|---|---|
| a. keys (`k:`) | While it runs, a program that you gave the keys gets the keys that you press from then on; Ctrl-C is never given to it and always stops it. | ask for a password and keep it; not react to `:q` | only keys pressed while it runs, and only with `k:`; keys typed ahead are thrown away at its start and end; Ctrl-C |
| b. screen (`screen:`) | It may fill a rectangle with letters in 16 colours, which the system draws; one line outside the rectangle belongs to the system and says which program has the keys. | draw a false prompt, a false `stopped`, a false password question | it cannot reach the system's line; only letters and colour numbers, no control sequences; **inside the rectangle nothing is to be believed** |
| c. waiting | A program may wait until a key is there or a time has passed, and is told which. | wait for ever; learn how long things take, and tell a later program by how it behaves | Ctrl-C; the time is coarse (50 ms); the 10 s count its running, not its waiting |
| d. saving (`edit:NAME`) | It may hand over once the whole new content of the ONE file that was named at its start, and the system's file command puts it in the file's place. | save rubbish, or save without being asked | no other file and no other block changes; old content or new, never half (what the file commands promise, `FILES.md`); you see that it saved, on the system's line |

Not promised: that the saved content is what you typed. Only the program knows that.

## The same in the words of `spec/Sandbox.lean` (text only, not compiled)
    structure Rights where
      read : List Space
      write : List Space
      keys : Bool                 -- may it have the keys
      window : Option (Nat × Nat) -- rows, columns that it may fill
      edit : Option File          -- the one file that it may replace
    inductive Ask where ...
      | wait (ms : Nat)                           -- a key, or the time has passed
      | show (row col : Nat) (cells : List Cell)  -- Cell: a letter and one of 16 colours
      | save (content : List UInt8)
    inductive Answer where ...
      | key (k : Nat) | timeout
    -- wait:  refused without `keys`; the key is the next one pressed since the command began; never Ctrl-C
    -- show:  refused unless every cell lies inside `window`; only `screen` changes, never the system's line
    -- save:  refused without `edit`, or if content is longer than a limit, or after a save; else the file named in `edit` has this content, and every other file and block is as before
    -- rights of a child stay `within` those of its parent, for the three new ones too; one program has the keys at a time
    -- Claim, added: what a program learns depends, beyond its readable blocks, only on the keys pressed while it held them and on the times of its waits

Open for you to decide: may a program that you gave `k:` also read blocks (a key logger that writes, if `w:` is there too)? Proposed: yes, what you type into an editor is meant for its file; the system's line shows every right while it runs.
