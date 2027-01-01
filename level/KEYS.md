# Keys, screen, waiting: the plan for the system side (for `vi`, without any file)
**Step 1, keys and waiting, is built and proved** (1 January; request 6, the word `keys:`), up to `whole_run`, but for what is marked as tested only; the words of the promises are approved and recorded (PINNED.md). Step 2, the screen, is still a plan. What follows is the plan as it was; where the built system differs:
* `keys:` is the **first word** of the line, before all `r:` and `w:`, and stands there once. Anywhere else the line is refused, with the sentence about names.
* No record 18. Record 12, the look for Ctrl+C, got a number: 1 is "50 ms first", 0 is "only look". It hands over all 4 bytes now.
* Each look takes one key, not up to 16. So Ctrl+C behind six letters comes at the seventh look.
* **What nobody has asked for is thrown away**, for every command, with `keys:` or without: once before the file of a program is read, once more right before the program starts, and once when a command ends, before the prompt takes a key. The up to 8 keys that `sys` itself keeps are made 0 at each prompt. So a Ctrl+C that was typed before the program began is gone, too. Each time costs 50 ms and 256 looks at most; a command that ends at once takes about 0.4 s in QEMU, with the typing.
  * It rests on the firmware: it says "no key" when it has none left. It is always exactly 256 looks, never "until there is no key", so it cannot hang.
  * If a key still came at the last look, the keyboard did not stop. Before a program `sys` then says so on the screen: "the keyboard does not stop: the program may get keys that were typed before"; and the program starts. At the end of a command nothing is said: what is left would stand at the prompt, letter by letter, and an Enter among it would be obeyed.
  * Between the last look and the first instruction of the program a key can still come. It counts as typed while the program runs.
  * **Tested only** (`sandbox/keys_test.py`; the sentence on the screen with 3 looks in the place of 256). No promise says it. The promises say that no key is *kept by `sys`* when a program begins.
* A key that no longer fits into the 8 places is lost.

**Not said by the promises:**
* That a key is handed over only once, and that keys come in the order in which they were pressed. `sys` does both: it takes a kept key out of its place when it hands it over, and the 8 places are used in a ring. Tested with seven keys. A `sys` that gives the same kept key twice would still keep the words of `serves`.
* That every key that was pressed comes, and that a person pressed it.
* How long 50 ms are.

The plan said: nothing of it is built, proved or tried. The sentences for spec/Sandbox.lean come from MUSL (libc/VI.md on keep_round1_musl); `edit:` is left out.

## What is typed
`keys: screen: NAME ..`, in any order with `r:` and `w:`. Today such a word is refused as a bad name, so no old line changes its meaning. Waiting is part of `keys:`; there is no third word. A child gets neither right: the 304 bytes of request 4 stay as they are. (So a shell cannot start `vi` yet.)
The two rights are two bits in one of our free cells, which `clean` makes 0 before each prompt. The tables of rights stay as they are, and so do the proofs about them.

## Requests
| rax | in | out |
|---|---|---|
| 6 wait | rdi: milliseconds, 0 to 10000 (0: only look) | rax 0: the time has passed. rax 1: a key, in rdx (low 16 bits: the key's number, next 16: the letter, as UEFI has them; Esc and the arrows have no letter). -13 without `keys:`, -22 for a longer wait |
| 7 show | rdi: the letters, rsi: how many, rdx: row + 65536 * column, r8: colour 0 to 15 | rax 0: they stand there. With rsi = 0 only the cursor goes there, and rdx gives rows + 65536 * columns. -13 without `screen:`, -14 memory, -22 outside of the rectangle, a colour over 15, or a byte that is not 32 to 126 |

## In ring 0
* **Two new records** in base.lean, as 17 is MUSL's: **18** `a`: wait 50 ms (a = 1) or not (0) with the firmware's Stall, then look for one key and hand over all 4 bytes. Record 12 hands over the letter only, so Esc would be lost. **19** `a b`: the cursor to column a, row b.
* **Wait:** `sys` counts steps of 50 ms in a cell, one round each, and looks for a key in each. So a wait has at most 200 rounds, and then it ends by itself. Who wants to wait longer asks again.
* **Keys pressed while the program computes:** `sys` looks every 50 ms for Ctrl+C anyway, and throws other keys away. With `keys:` it keeps up to 8 of them; more are lost. What was typed before the program began is thrown away at its start, the rest at its end.
* **Show:** one round more, as for request 4, so that `sys` sees the letters before it draws: record 19, then record 8 as today.
* **The end:** the screen is cleared before the prompt comes back.

## Who ends it
Ctrl+C, at each look: it is never given to the program. And the time: 10 seconds **from the last wait on**, not from the first request. Else `vi` would end after 10 seconds. So with `keys:` a program may live for ever, until Ctrl+C. Without `keys:` nothing changes. **This is for the owner to decide.**

**Does a loop of waits of 0 ms keep Ctrl+C away?** It must not. Every request 6 looks at the firmware's keys first, also if a key is kept already or the wait is 0 ms; and a program that does not ask is looked after every 50 ms, as today. One trap: the time begins anew at each wait, and so does the 50 ms count; so the look must lie in the wait itself, before the answer. Each look takes all waiting keys, at most 16, because Ctrl+C may stand behind others. So it ends the command at the next look: at most about 50 ms later, and one look more for each 16 keys before it.

## What the program can never draw on
* **Row 0**: the system's line, with the rights and the name as typed.
* **The last row**: a letter in its last column makes the firmware move the whole picture up, row 0 with it. So the rectangle is all but two rows.
* For the same reason **request 3 (print) is refused in a command with `screen:`**, for its children, too: a printed line moves the picture as well.
* Inside of the rectangle nothing is to be believed, a false prompt neither.

## The promises
| | what it says then |
|---|---|
| `never` | as it stands: no record 18 or 19 touches a disk |
| `typed` | new: a key gets into the memory of a program only as the answer to request 6, and only if `keys:` was typed; each order to draw lies in the rectangle, has letters 32 to 126 only, and comes only if `screen:` was typed |
| `blind` | the words stay. The keys are an answer of the firmware, and two machines in the same state get the same answer already (`same`). The new records must go through its proof. Of the time the **answer** says only "a key" or "the time has passed", never how long it took |
| `serves` | two lines more: a wait is answered with a key that the firmware has reported, or with 0 after that many steps; a picture is ordered as asked. `Counted`: behind a wait the time begins anew |
| `stands` | as it stands |

**What may not be promised of the time:** that a program does not learn when a key came. It can ask for short waits one after the other and count the answers: about 50 ms exact. And it can count its own loops between two interrupts (SANDBOX.md, "Time"), which is finer. `blind` says that what it learns depends on no block that it may not read; it says nothing about how long things take.

**Said of the screen is only what we order from the firmware**, not what one sees: our model has no screen. That the firmware then changes only these cells is believed.
**Assumed in addition**, for the owner to read before it is written: what the firmware does at Stall, at setting the cursor, at clearing, and how many rows and columns it says. They go into the line `gate` of `Believed`. What is not said: that 50 ms are 50 ms, and that a key was really pressed by a person.

## Planted, each to be refused
1. a key handed over without `keys:` 2. a key that the firmware has not reported 3. Ctrl+C handed over 4. a wait that never ends 5. a picture over row 0 6. one letter too many at the right edge 7. a byte 10 or 27 among the letters 8. print still allowed with `screen:` 9. a child that has its parent's keys 10. one that looks for Ctrl+C only when a wait has passed, so that a loop of waits of 0 ms keeps it away 11. one that hands over a kept key without looking first.

## Where this is not what VI.md says
`show` has one colour for each request, not one for each letter; a byte without a letter is refused, not drawn as `?`; two rows are kept back, not one; the time begins anew at each wait, it does not stop while waiting. (To subtract the waiting we would need the clock inside of a wait. Counting the steps instead is a little wrong each time, and `vi` would end after some minutes.)
MUSL's letters (`paint`, record 17) are not needed for this: the firmware draws. They can come later under the same requests.

## To look up or measure first
How fast the firmware draws a full picture; whether its keyboard driver gives Esc at once on a serial line; how it throws away waiting keys. If a full picture takes more than about half a second, `paint` is needed at once, and that is not in the hours below.

## What it costs
My own hours, guessed from what earlier pieces took (the clock in `serves` and the unit of time: under an hour together; a new record with its proof: longer). Not a promise.

| | hours |
|---|---|
| 1. sys.lean, base.lean, a small test program in QEMU; the measurements above | 2 |
| 2. the two records proved on the machine code, and the start, which must ask for the size | 2 to 3 |
| 3. the rounds of `sys`: tables, rights, blind, the typed line | 2 to 3 |
| 4. the promises up to One.lean, the planted systems | 2 |
| 5. pins, documents, full run with faults (2 hours of machine time) | 2 to 3 |
| together | **10 to 13** |

It is done in two steps: **keys and waiting first**, about two thirds, each with its own full run; then the screen. Steps 1 and 2 can begin as soon as the sentences stand; spec/Sandbox.lean and `Believed` are changed only after the owner has read them word for word.

## Passing on rights: `share:`
Typed behind `keys:` and before `r:` and `w:`. A program with it may give its rights, all or a part of them, `share:` included, to the programs that it starts. Without it a program that it starts has no right at all: no block, no key. Nobody gives what it does not have. The parent keeps its own.

**What a person should know who types both, `keys: share:`**: a program can give `keys:` to a program that it starts, also to one that it has read from the disk, and the parent stands still meanwhile. Then the child gets what is typed: also what was meant for the parent, a password for example. Nothing on the screen says which of the two is asking. The keys belong to the command: who asks next gets the next key, parent or child, and what the system keeps (8 keys at most) is handed to whoever asks. A parent that does not want this must not give `keys:` on. And a child may ask again and again, 10 seconds from each wait, so it may live until Ctrl+C; the parent waits for so long.
* Ctrl+C is never handed over, to a child as little as to the parent. It ends the whole command, parent and children, also while a child waits.
* `screen:` cannot be typed yet, and a START that asks for it is refused: the word in the request may be 0 to 3.
* Where the rights lie: a table and one word behind it for each process (`rightsOf`, proofs/Rounds.lean). No program can write there.

## For later
**Rights that change while a program runs** (the owner's wish, "probably much much later"): for example one that expires. Then the next request is refused, and nothing else happens ("just refuse next request is all"). Nothing is built for it.

**The time as a choice of each run** (the owner's wish; nothing is built): `time:600` in front of the name, in seconds; 10 if it is left out.
* *What changes:* the word is read where `keys:` is read; the number of units (20 for each second) goes into a free cell, which each prompt sets to 200. In the sentences: `Late` has this cell in the place of the 200, and so has `since_first`; `Started` says that the cell holds what was typed; `Counted` says that it stays. `serves` and the line `gate` of `Believed` keep their words.
* *How long:* the product is taken in 64 bits. The unit is what the processor's clock counts in 50 ms, about 150 million at 3 GHz. With at most one day (1,728,000 units) the product fits as long as the unit is below 10^13, a clock of 200,000 GHz. So: 1 to 86400 seconds, all else is refused as a bad word. Without a bound the product could run over, and the time would be too short, never endless.
* *A started program* gets no time of its own. There is one clock for the whole command, as today, so it has what is left. Nothing is to be built or proved for that. But with `keys:` the time begins anew at each wait, for 600 seconds as for 10.
* *What is lost:* nothing for the disk. A program that hangs holds the machine for so long; Ctrl+C ends it before.
* *Estimate:* about two hours of this session, the full run of the checks included.
