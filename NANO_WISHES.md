<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Where nano got in the way
Noted while writing `nano/step.lean` (250 lines) and `nano/pixels.lean`, with nano at 5850fd92. Both were accepted at the first try, which took knowing the list in nano's `Testing/programs/cli/README.md`. "Workaround" is what stands in our file.

| wanted | smallest example | what we did |
|---|---|---|
| read a list that was built | `def m (x : List UInt8) : List UInt8 := let o := put [] 1; put o (rd o 0)` | the program is called again and gets its own output as input ("phase" in the state). This costs a copy of everything for each pass, and phases that have nothing to do with the task |
| a list's length in front of it, before it is built | block of a tool: 4 bytes of length, then the words | every length is computed by a second function that walks the same way as the one that writes (`size1` and `word`, `wide` and `drw`), and the proof must show that they agree |
| text constants | `": no such file, or damaged"` | numbers with 8 letters each, `lit 8 x c 5 (p + 8) 0x656c69..`; made by a script, unreadable |
| a function that returns a list and has no use for the input | `cel`, `pad`, `p4` | `x` is handed along unused |
| records and enumerations as state | the state of the command line: phase, line, text, rows | offsets into one flat list, six `UInt64` arguments in every function (`s a d b g`) |
| input above 1 MiB | a file of 1 MiB with our state in front of it | our limit for a file is 900000 bytes |
