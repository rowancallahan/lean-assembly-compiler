<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Changing files: the plan
**So far: all six operations, as a Lean function that gives the orders (`files/Change.lean`) and as a nano program (`files/nano/change.lean`). Tested against each other. Proved of the Lean function, for all six operations and every disk whose sectors have 512 bytes: the whole promise `Right` of `spec/Files.lean` (`right` in `proofs/Others.lean`). What it accepts was allowed, and afterwards the tree is the new one (`does`); wherever the orders stop, with any of the writes since the last flush on the disk and others not, the reader gives the old tree or the new one (`safe`), and the disk is sound, so the next operation can begin (`goes_on`); every other entry of every directory keeps its 32 bytes at its place, so dates, marks, sizes and long names (`kept`); the last order is a flush (`settled`); every write is a whole sector of the range and never the first one (`inside`); a refusal has a true reason (`reasons`). And of the nano program: whenever it writes, it writes exactly the orders of the Lean function, so all of this holds for them too (`nano_strikes`, `nano_right` in `proofs/NanoRight.lean`). Of the assembly around it nothing is proved.** What is to be proved stands in `spec/Files.lean`; the structure `Right` at its end is the whole promise.

**THE assumption about the disk: when the power fails, it has written each physical sector, also one of 4096 bytes, wholly or not at all, so a block that we did not write keeps its bytes; and when it reports a flush as done, all earlier writes are there.** Without a flush, any of the writes may be there, in any order (`Stop`). Some disks break it: Dell's guide for 512e disks says that a power cut can damage the blocks beside the one that is written. Then `safe` is lost; more below.

**One switch.** Every operation prepares what nobody can see yet, then writes **one sector** that switches from the old tree to the new one, then cleans up. The disk stays FAT32, and its meaning is what our proved reader says.

| | orders to the disk | if it stops here |
|---|---|---|
| 1 prepare | the content into free clusters, their chain into both tables; **flush** | old tree, some clusters lost |
| 2 switch | the sector with the directory entry: first cluster and size; **flush** | old or new |
| 3 clean up | the old chain becomes free in both tables; **flush** | new tree, some clusters lost |

| operation | the switch |
|---|---|
| `write`, also of a new file; `mkdir` | the entry |
| `append` | the entry. If there is no such file and the new content is empty, it is `write`. The whole file is copied, unless the new bytes fit into its last cluster: the table and the size cannot change in one write, and between them the file would be damaged |
| `delete`, `rmdir` | the entry is marked as deleted; the pieces of its long name go with it if they are in the same sector, else in step 3. A stop between leaves pieces that belong to nothing; `ls` counts them |
| `rename` in the same directory, to a free name | the entry gets the other name; its long name goes, as with `delete` |
| a new name in a full directory | the table: the last cluster of the directory gets a next one, which has the entry in it already |

**What is behind it**
1. **The system offers `flush`, not only read and write**; behind it is FlushBlocks of the firmware, trusted. Without the flush between 1 and 2 a disk may write the entry first, and the file points to rubbish.
2. **Free is not enough on a hostile disk.** Our reader reads a directory even if the table calls its cluster free, and two files can share clusters: a write or a freed chain would then change another file. So the library first walks the whole tree and refuses unless no cluster is used twice (`Sound`). After any stop the disk is still sound (`goes_on`): no repair is needed, but lost clusters stay lost until somebody frees them. Later: `sweep`, which does.
3. **No rename across directories, and none onto a file that exists.** Both need two sectors at once. Two entries for one file is a damaged disk: `fsck.fat` cuts one of them to 0 bytes. `mv` does it as a copy and then a delete: a stop between them leaves both files whole, never none. A directory does not move across.
4. **The free count in FSInfo is set to "unknown"**, which FAT32 allows, in step 1, and never touched again. A number would be wrong after a stop. `fsck.fat` then says "uninitialized" and exits with 0; with a wrong number it exits with 1.
5. **The first table counts**, as for our reader; both are written. After a stop they can differ, but whoever reads the second one also finds the old or the new tree.
6. **Behind the end of a directory there can be old rubbish.** A new entry in the place of the end mark would bring it to life. So the next entry gets the end mark first: in the same sector, or in step 1.

**Disks with physical sectors of 4096 bytes that show blocks of 512 (512e).** To change one block they read 8, change one, and write all 8.
By the assumption at the top `Stop` still fits: of the blocks between two flushes some are new and the others old.
- *What is promised:* NVMe has a number for it, AWUPF: a write up to this size is after a power cut all old or all new. One block is the least it can say. That neighbours in the same physical sector stay, I found nowhere. For ATA I found definitions of the two sizes and no promise. Dell's guide for 512e disks says that a power cut during such a write can damage neighbouring blocks without a message, and that most client disks of its time had no protection against it. The texts of the standards could not be read here (their hosts are blocked); this is from search results and must be looked up.
- *If the assumption is wrong,* and a cut can make the 8 blocks unreadable, `safe` is lost, and not only at the switch (`test/files_groups.py`):

| write | what else is in its 8 blocks |
|---|---|
| content into new clusters | nothing in use, if clusters have at least 4096 bytes and begin at a multiple of 8 blocks of the disk; else perhaps other files |
| the count of free clusters (step 1) | the first sector of the volume: without it nothing can be read |
| the tables (steps 1 and 3) | the chains of other files. The second copy is no help: our reader uses only the first, and no flush is between the two |
| the entry (step 2, the switch) | other entries of the directory; with small clusters also other files |

- *A workspace made with `mkfs.fat -F 32 -s 8` and prepared once with `files/workspace.py`* has no writes of the second kind: its count is "unknown" already, and then neither the Lean function nor the nano program touches that sector. And its clusters begin at a multiple of 4096 bytes. `test/files_groups.py` looks at both. If another computer writes files to it, that one may put a number there again; our next operation then writes "unknown" once.
- *For later:* a reader that takes the second table if the first cannot be read.
- *Writing all 8 blocks at once* repairs nothing if the sector can become unreadable. The tables could be written with a flush between them and a reader that takes the second; but the directory has no second copy, and the root cannot move without a write to the first sector. So on FAT32 there is no full repair without a log that other computers would not replay.

**Flush.** The common firmware EDK2 drops it for SATA and USB disks and answers "done" (`AtaBlockIoFlushBlocks`: "return directly"; found by `test/files_box.py`). So the sandbox sends it itself, past that function. Seen in QEMU: on SATA, USB and NVMe the disk gets the writes and flushes of the Lean function, one by one. Without them our promise would hold only for a disk that keeps the order of the writes: 15 of 40 subsets of the writes of `save` over an old file left neither the old nor the new tree.
**Errors of the disk.** Every answer of the system but 0 means: not done. Each command asks for one flush before its first write; if that is refused, or a read fails before anything was written, nothing is written, and the user reads why. After an error of a write or of a later flush nothing more is written, and the user reads that it was not finished: the disk is then as after a power cut at this place, so the old tree or the new one is there (`safe`; assumed: a block whose write failed holds the old or the new bytes). No writing with a weaker promise. A disk may say only at its second flush that it cannot (QEMU does not even pass on the first, as there is nothing to flush): then the first command stops behind its first group, with the old tree, and the next ones write nothing. On USB after an error of a write the firmware does not reach the disk any more, and the sandbox stops; start again.

**The price:** a changed file needs room for the old and the new one together.

**One limit for a workspace:** 65534 clusters, 256 MiB if they have 4 KiB (`wide` in `files/Change.lean`); a larger one is refused with a sentence. The reason is nano's input of 1 MiB: the table and the map of used clusters go through it in every round. An idea for later: a window of the table instead, or a nano that takes more. A file has at most 900000 bytes; this is not nano's limit any more, its content does not go through the program.

**Names that are refused:** those with a byte that FAT does not allow in a short name: small letters (typed ones become capitals first), all that is not visible ASCII, and `" * + , . / : ; < = > ? [ \ ] |` (`letter` in `spec/Files.lean`; the one `.` between name and ending is not part of the name). Nothing is written then, and the reason is `illegal`. A typed path can have such bytes, as marks: `a\x2fb` would be an entry `A/B`, which `fsck.fat` calls bad, and `\xe5` in front a deleted entry. If such a file is there already, `cat` and `ls` read it, but it cannot be changed or deleted here, nor anything below such a directory. A `\` in shown output stands twice in the sandbox, and is typed once.

**The program runs in rounds.** In: a state and the sectors it asked for. Out: the state and records: read, write these bytes, write from the content, write the first bytes of another sector and then the content (for `append`: so the old bytes do not go through the program either), flush, the end and its reason. The head of `files/nano/change.lean` says it exactly. If the first byte of the input is 16 or more, it is a typed line, and the program says which operation it means (`files/nano/wanted.lean`, a part of the same program). Whoever carries the records out (now `test/files_host.c`) decides nothing. In the sandbox this is `files/process/rounds.lean`, a little machine code in the process itself, started by `run.S`: it runs with the rights that were typed, so a mistake in it stays in the workspace.

**What is typed** (`spec/Wanted.lean`): `wanted` says which operation the words of a line mean, or why they are unclear: a name is missing, this is no name, `mv` to another directory, more words than names, more than 255 names in a path.
- *Proved, `wanted_eq` (`proofs/NanoWanted.lean`):* the nano program says the same, for each command and each line of less than 1 MiB.
- *Two mistakes of the assembly that did this before are gone:* `rm k/a/a/..` with 256 names behind `k` deleted `k`, because their number was one byte; and `rm a b` deleted `a` and said nothing of `b`. Both are refused now.

**nano = Lean** (`proofs/NanoRight.lean`). `spec/Strikes.lean` says what one does who starts the program in rounds and carries out each record at once (`strikes`).
- *Proved:* for each operation and every disk with sectors of 512 bytes, the first round that writes anything writes the orders of `change`, all of them and nothing else, and then comes the end. Without writes it never says that all is done. Assumed: at most 255 names of 11 bytes; for `rename` a new name in the same directory; less than 4 GiB of content; fewer than 2^32 blocks (`Sent`).
- *Only tested:* that it does write whenever the Lean function does, and that a refusal has the same reason. A mistake there would be a refusal without need or with the wrong sentence, and nothing changed.
- *An example* is computed at each check, eight operations one after the other, by Lean's interpreter and not by its kernel.
- *Each record is read on the disk as it is then*, also the old bytes of a record of kind 6 (`append`), after the earlier writes of the same round: so does a machine. That this is the same as on the old disk is proved from the order of the writes (`change_calm`, `proofs/NanoCalm.lean`): blocks of free clusters come before all blocks in use, and no block in use is written twice.

**The machine code of the nano program** (`code/change.sh`, `code/Change86.lean`), on Kraken's model of x86-64, by nano's theorem for its compiler:
- *Proved, `code_ends`:* started as nano's theorem wants it, with 33555255 bytes of work memory and 2 MiB for the output, for every input of up to 2^20 bytes: it comes back, and either `Change.m input` stands in the output and the status is 0 or 1; or a list on the way got longer than 2^21, the status is -2, and nothing outside of the work memory has changed.
- *Proved, `code_strikes`:* in rounds, carried out record by record, the first round that writes anything writes exactly the orders of `change`, and then comes the end. A round in which the code gives up orders nothing, and all rounds before the last only read. So nothing is assumed about how long the lists get.
- *Only tested:* that it does not give up for real disks. For made-up states it could.
- *Taken as given:* that the file `change.x86`, which nano made while running, holds the bytes that nano's compiler, as a function in Lean, gives for this text.

**What `safe` rests on in the assembly:**
1. The first input is the one of `begin'`: the number of blocks, the length of the content, the names, the operation.
2. Each round starts the program with the state and the blocks that were asked for, in this order and nothing else. The content stays as it was: no nano program writes there.
3. The records are carried out in their order, each write to block `a` of the workspace, with `a` below its length, and with the bytes that the record means (kinds 2, 3 and 6).
4. Kind 4 is a flush, and nothing is written before it said "done".
5. After any answer but 0, and after a record that makes no sense, nothing more is written.

That is `files/process/rounds.lean`: 299 instructions in the base's own language (`Ins` in `start/base.lean`), each one known to nano's decoder for Kraken (`test/run_decoder.sh`). One loop inside another, two loops that copy, no stack. It leaves its own code at three places only: to the nano program, to `int 0x80`, to the end. It stops with "a record that makes no sense" also if a record or the state is cut short. It begins where the process begins, but for two instructions: it takes the first space of `w:` as the workspace, copies the typed words, lets the nano program say what they mean, and asks whether the disk has a flush. What is left in `run.S`: the number of the command; for `cat` and `ls` it reads the file; the messages.

`cp a b` is two runs of the nano program in one process, and both are `rounds.lean`: the operation "read" looks at the whole tree as each other operation does, and names the sectors of `a` (records 7 and 8), which `rounds.lean` puts where the content is; then `b` is written as by `save`. So nothing is copied on a damaged disk.

**What is proved of it** (`spoken_typed`, `proofs/CarryStart.lean`; from the copied words on `typed`, `proofs/CarryTyped.lean`), on a small machine for these instructions (`proofs/Carry.lean`). A run of the nano program is one step there, and so is `int 0x80`; what it may answer is `Reply`.
- *Proved:* it asks for a flush first; then each write and flush is the next one of the orders of `change` for the operation that `wanted` says, with the right bytes, and in the workspace. `cp` reads the first file before; what it copies is the content that this file has in the tree (`nano_reads`, `proofs/NanoSend.lean`). After an answer other than 0 it asks for nothing more. If it ends with 0, all orders are done; if with 1 to 6, nothing was written. If the words are unclear it writes nothing, and ends with the reason, or with "too long"; for `cp` it may be a reason of the first file, which it reads before it looks at the second name.
- *Assumed:* what `sys` gives a process, words, rights and registers, and the number of the command in r10 (`Fresh`; for each line of less than 1 MiB there is such a memory, `fresh_some`), fewer than 2^32 blocks, sectors of 512 bytes; that the nano program gives what the Lean function gives or gives up, and changes no memory of the process but its output.
- *Not proved:* that it ends; that it ends with 0 whenever it could; that a refusal has the right reason; that the system answers as in `Reply` (`saved`, below, puts `serve` in its place; that `sys` does this is in `joined`); the rest of `run.S`.
- *Tested:* under Linux, in QEMU, and with 35 planted mistakes in it and in `run.S`.

**The same for the bytes** (`typed86`, `code/Carry86.lean`, by `code/carry.sh`), on Kraken's model of x86-64: the bytes of `rounds.lean` and those that nano's compiler gives for `change.lean`, together in one memory, from the first instruction of the process on. Every instruction is Kraken's, also `jmp r15` behind the system call. Only `int 0x80` is not, Kraken does not know it: what it does is `After`, which is `Reply`, and that it leaves the code and the pages of the process.
- *Assumed besides:* where the pieces lie (`Room`, `Loaded`; `files/process/build.sh` looks at each program that it is so), and that there is no data where the code is: Kraken keeps the two apart. The rights lie in the same 2 MiB as the code, but behind it. That such a state exists for each line, and an answer to each request, is proved (`state_some`, `after_some`).
- *Not proved:* the same as above, and that `change.x86` holds the bytes that nano's compiler, as a function in Lean, gives.

**All together** (`saved`, `code/Saved86.lean`): `save`, `add`, `rm`, `mv`, `mkdir`, `rmdir`, `touch` or `cp` is typed with `r:3 w:3`, and **the power is cut at any moment: the tree of partition 3 is the old one, or the one after the operation that the typed words mean, and every block outside of it is as it was.** It is about the bytes on Kraken's x86-64, for any number of steps, with the answers of `serve` (`spec/Sandbox.lean`) or an error of the disk.
- *It needs `Stop` of the disk*, the assumption at the head of this file. If a cut can damage the blocks beside the one that is written, "old or new" is false; "nothing outside" then still holds by `typed_only` (`proofs/Settled.lean`), if the partition begins and ends with a physical sector.
- *Not proved:* that it ends. That the program file is loaded and started as `Handed` says: see "From the typed line on".

**`sys` in the place of `serve`** (`answers`, `proofs/Asking.lean`), about the Lean source of `sys.lean`. *Proved:* whatever a round of `sys` does while a command runs, if the records keep to `Obeys`, its process gets the answer that `serve` gives, or sees nothing of the round, or never goes on; and the disk gets the order that was asked for, once, or none; a command that ends adds one flush. If the round is cut off in its middle, also in the middle of an order, the disk has been told this order or nothing (`begun`).

**The process behind its page tables** (`run_held`, `code/Flat86.lean`). `saved` is about Kraken's processor with one flat memory; a process of the sandbox has page tables. *Proved:* if registers, flags, rip, data and code are the same at the start (`Held`), then after any number of steps behind the tables they are the same again, or the flat machine is stuck at that point, as at `int 0x80`; or the machine behind the tables is stopped, because it would write to what it may only read, the typed words, the rights or its code. (In `joined` that does not come: `Crossed` says that all steps were made.) An interrupt between any two instructions changes nothing of this, if all registers, flags and rip come back and the memory of the process stays (`Held.again`). *Assumed:* the processor takes the same instruction from the bytes as nano's decoder (`Reads`).

**The two joined** (`joined`, `code/Joined86.lean`, by `code/carry.sh`). The process runs behind its page tables, is interrupted as often as one likes, and `sys` answers it. The power is cut at any moment, also in the middle of a round or of an order. *Proved:* **the partition has the old tree or the one after the operation that was typed, and every other block of the disk is as it was**. This is said up to the moment at which the process itself, step by step in ring 3, comes to the end of `rounds.lean` (`Comes`). That it asks for something that `sys` does not take for a block or a flush never happens (`same_request`): as long as `rounds.lean` runs. It begins with the first instruction of the process. What `run.S` asks for behind the end of `rounds.lean` is not in the theorem.

**With the machine code of the base** (`machine_files`, `code/Machine86.lean`, by `code/carry.sh`). `joined` speaks of records that keep to `Obeys`; here nothing is assumed of them. The machine stands at the head of the base's loop and does record after record, any number, with the base's own machine code (`Flows`), as long as the command runs. *Proved:* **at each head of the loop, and in the middle of each record, a power cut leaves the old tree or the one after the operation that was typed, and every other block as it was**. It ends with the record in which the process comes to the end of `rounds.lean` (`Passed`), and this record is still in it; or with the command, or if the machine stops. It puts together `does_record`, `does_these`, `does_keys`, `does_disk`, `does_flush`, `does_boss`, `does_wipe` and `does_ring9` with `joined`. *An example:* `whole_some` (`code/Example86.lean`): for each firmware model with at most 600 disks there is a machine that meets all assumptions together; the clock has just interrupted the process.

**From the typed line on** (`typed_starts`, `proofs/Starts.lean`; `enter_machine`, `code/Placed86.lean`, by `code/carry.sh`). Enter is pressed; three rounds later `sys` begins to look for the file on partition 1, with nano's `fat`.

*Proved for any program file:* it looks for 3877 rounds at the most. Then the prompt is back, and one of these is true: the rights are not within the limits; FAT says that there is no such file, or a table on the way to it is damaged, for example if its clusters form a circle; the file is empty, or has more than 1 MiB; the volume says that it is larger than partition 1; or more than a million bytes had to be read to find it. Or the file is known, and it is the one that `Sandbox.program` names (`spec/Program.lean`, `typed_program`). In the round that follows, before the first step of the program, its 64 MiB are: the bytes of the file, the typed words with a 0 behind each, the 64 bytes with which a program ends, its rights, and zeros everywhere else; and each register is what `SANDBOX.md` says. The disk is as it was. A program file has no header, so nothing else of it is checked.

*What is read for it* (`found_reads`, `proofs/OnlyReads.lean`): in all these rounds, the last one too, whatever rights are typed, the records write no block and read only blocks of partition 1 of our disk, as the table in block 0 says.

*Proved for the commands on files:* if this file is the one that was built (`Built`), then all of it is done by the base's own machine code (`enter_machine`): it stands at the head of its loop as it always does (`Head`, `proofs/March.lean`: from its first instruction on), Enter is pressed; then the prompt is back, nothing was written, and it came back at the look at the rights, or the search took more than 3877 rounds; or the command runs, the disk is still as it was at Enter, and from then on `machine_files` holds; or the machine has stopped, and nothing was written; or the process has come to its end in its very first run. *An example:* `built_some`: there is such a file. *No example yet* in Lean of a machine that has come from its first instruction to such an Enter; QEMU does it at each command.

*A mistake that was here until commit 4892b68a1:* `joined`, `machine_files` and `enter_machine` had the words "or `rounds.lean` had come to its end before" in a form that is always true (there is some state at the end, not: this process is there). So they promised nothing about a power cut. Found by an independent reader in a theorem of the base, then looked for here. Now the end is a place that the process itself comes to.

### The chain from the key to the disk, a line per theorem

What happens when `r:3 w:3 save a.txt words` is typed. Each line is proved, and says what the next one needs. "Joined": it is used inside `enter_machine`; the others stand for themselves.

| | step | theorem | joined |
|---|---|---|---|
| 1 | the machine code of the base starts, and does the records of `sys` one by one; at each head of its loop it is in a round of `sys` (`Head`) | `first_step`, `each_between`, `proofs/March.lean` | the form `Head` |
| 2 | the keys give the line: letters, Backspace, no more than 200 | `keys_line`, `proofs/Keyed.lean` | no: `enter_machine` begins at Enter, with the line in memory |
| 3 | Enter: the line means what `spec/Typing.lean` says: rights, name, words | `typed_line`, `proofs/Enter.lean` | yes |
| 4 | the name is looked for on partition 1; the file is the one that `spec/Program.lean` names, or the prompt is back | `typed_program`, `proofs/Starts.lean` | yes |
| 5 | meanwhile no block is written, and only blocks of partition 1 are read | `found_reads`, `proofs/OnlyReads.lean` | no |
| 6 | the process has the bytes of the file, the words, its rights, else zeros, and the right registers | `typed_starts`, `proofs/Starts.lean`; `started`, `code/Placed86.lean` | yes |
| 7 | rounds 3 to 6 are done by the machine code of the base | `whole_round`, `seek_code`, `code/Placed86.lean` | yes |
| 8 | behind its page tables the process does what it does with one flat memory, and an interrupt changes nothing | `run_held`, `code/Flat86.lean`; `came`, `code/Joined86.lean` | yes |
| 9 | its bytes, `rounds.lean` and what nano's compiler makes of `change`, ask for a flush and then for the orders of `change`, in their order, for the operation that the words mean | `typed86`, `code/Carry86.lean` | yes |
| 10 | `sys` answers each request as `serve` does, and gives the disk this order and no other | `answers`, `begun`, `proofs/Asking.lean`; `same_request`, `code/Joined86.lean` | yes |
| 11 | each record of it is done by the machine code of the base | `went`, `cuts`, `code/Machine86.lean` | yes |
| 12 | the orders of `change`, cut at any place: the old tree, or the new one, and nothing outside of the partition | `safe`, `proofs/Safe.lean` | yes |
| 13 | **all of it: from Enter on, at each moment at which the power may go** | `enter_machine`, `code/Placed86.lean` | |
| 14 | the command ends with a flush by the system, so at the next prompt nothing is open | `nothing_open`, `proofs/Settled.lean` | no |

It stops at the end of `rounds.lean`: that the process then only writes its message is tested, not proved. That a command comes to its end is not proved either.

**The conclusions can be false** (`code/Fails86.lean`): a small FAT32 disk, `save a.txt x` is typed, and the first sector of the partition is lost: this is neither the old tree nor the new one (`third`). For this disk the conclusion of `joined` is false on a machine that meets all its other assumptions (`joined_fails`); that of `machine_files` is false as soon as the disk has been told this order, or is told it by the next record (`cuts_fail`, `cuts_fail_next`); and `enter_machine` allows no place where the disk has changed before the program runs, or where this order comes next (`enter_fails`: but for a process that comes to its end in its very first run, and that such a run cannot be is not shown).

### What stays assumed

All of it, in one place, for `enter_machine`. Nothing here is proved; where it is tested, the test is named.

1. **The disk.** `Stop`: a cut leaves each block old or new, and touches no other; a flush that was answered with 0 is on the medium. A block has 512 bytes also after an error. If blocks share a physical sector that a cut can destroy, see the head of this file.
2. **The firmware.** Its calls do what `Reply` in the proofs of the base says (`SANDBOX.md`): they write only where they may, and a "done" is true.
3. **The machine code of the base** does its records, proved (`does_*`). What is believed for this: the model of its instructions (`proofs/Moves.lean` and `Does.lean`), the calls of the firmware (2), and that the programs of nano that the base starts give what the Lean functions give (`Progs`; that is nano's theorem for its compiler, which is not joined to this). `sandbox/obey.py` compares the records with `Obey` in QEMU.
4. **`ring.S`** (`Means` and `Crossed`, `code/Crossing.lean`): all registers, flags and rip go from the context into ring 3 and back; an interrupt comes between two instructions, never in the middle of one (so `run.S` has no `rep`); if the number is 128, an `int 0x80` stands where the process has stopped; so no device may raise 128. Kraken does not know the instructions for this. Tested: `keep` in `sandbox/test.py`.
5. **The processor in ring 3.** It walks the page tables as nano's `walk` says, and does what Kraken's x86-64 says; it takes the same instruction from the bytes of the program as nano's decoder (`Reads`), and `int` is none of them (`Ints`).
6. **The file on partition 1 is the one that was built** (`Built`): the number of the command and the jump, `int 0x80` and `jmp r15`, the bytes of `rounds.lean`, and what nano's compiler, as a function in Lean, makes of `change`, each at its place. `files/process/build.sh` compares these pieces in each program.
7. **What is left of `run.S`.** For the commands that change files: nothing but what comes behind the end, a message. `cat` and `ls` write nothing; `rounds.lean` only finds the names in their words. Tested: `test/crash.py`, `test/faults_process.py`, `test/files_box.py`.
8. **The state at Enter.** The line on the screen is as it was typed, `r:p w:p`, a name and words, with 200 letters at the most (`Sandbox.line`); each block of the disk has 512 bytes; the disk has a number below 2^32. The state of `sys` itself is not assumed, only that the machine has come to it from its start (`Head`). So that `machine_files` does not speak of nothing, `machine_some` and `whole_some` (`code/Example86.lean`) write down one machine, with page tables, gates, rights, process and the base's own memory, and prove that it meets all assumptions together, for each disk, partition and typed line. It assumes that nano's compiler, as a function in Lean, takes the text of `change` and gives at most 1 MiB (the program that is built has 171676 bytes).
9. Lean's kernel, nano's text of what its programs mean, and Kraken.

*Not assumed and not proved:* that a command comes to its end, or does what was typed if nothing goes wrong; that a message on the screen is right.

**It runs in the sandbox** (`SANDBOX.md`): `r:3 w:3 save a.txt some words`, `add`, `cp`, `mv` (only in one directory), `rm`, `mkdir`, `rmdir`; `r:3 cat a.txt`, `r:3 ls sub`. `cat` and `ls` use the proved `fat`, `dir` and `list`. A path is refused if one of its names stands twice (`once`), as on the trusted screen.

![save, add, cp, mv and ls in the sandbox](files/screen.png) It needs no nano that frees memory: 44 MiB of work memory are enough, what a process of the sandbox has. A line is at most 1 MiB long.

**How others state it.** FSCQ (Chen and others, SOSP 2015): a condition for every crash state, and a disk that may keep unsynced writes. Its successor DFSCQ (SOSP 2017): crash states as trees. Yggdrasil (Sigurbjarnarson and others, OSDI 2016): every state after a crash must be one that the specification allows. `safe` is of this last kind. They keep a log; we have none, because other computers would not replay it: the price is point 3. The order "never point to what is not yet written" is known as soft updates (Ganger and Patt). From the papers' summaries, not read in full; nothing copied.

**What the look at the whole tree costs, before each operation.** It protects against a hostile program that changes the disk between two of them. A workspace of 1 GiB, 10,000 files, 200,000 clusters: 1.2 to 1.4 MiB to read, and 0.4 to 0.5 s in the Lean program on the test machine; without the disk. The nano program, with 10,000 files on 256 MiB: 0.6 MiB to read, 8 or 9 rounds, 20 to 24 ms with a write of 900000 bytes (`test/files_cost.py`).

**On a damaged disk nothing is changed, and the user reads:** "nothing changed: this disk is damaged, or its files share space. Its files can still be read; copy them to another disk". All sentences: `Reason.text`.

**What stays as it is:** every byte of the directories but the entry itself and the end mark behind it; so dates, marks and long names of others (`kept`; the end mark is tested only).

**The power cut, tried in QEMU** (`test/files_box.py`): killed at a random moment, the image is always the old one with the first orders of the Lean function, old tree or new. Started again, `ls` and `cat` show this tree, and it can be written. What a cut does to a real disk was not tried.

**The steps**
1. In Lean a function that gives the orders (`Library`), and beside it the nano program, a machine that asks for sectors like `drive`. `write` first, on disk images.
2. Tests: after every prefix, and after random subsets between two flushes, `fsck.fat`, mtools and our reader; two of three disks hostile; planted mistakes: a flush left out, the switch too early, only one table, the old chain freed first.
3. `delete`, `rename`, `mkdir`, `rmdir`, `append`. 4. The proofs about the Lean function, and that the nano program gives the same orders (done). 5. `cp mv rm mkdir touch` (done). `touch` appends nothing, and `append` of nothing makes an empty file if there is none: one operation, an old file is never emptied, and there is no clock to set. So `add` without words does the same. `mv` changes a name in its directory; to another directory: `cp`, then `rm`. As one operation it could not be safe: between the two entries a power cut leaves both, with the same clusters.

**Decided:** no clock, so a new file is dated 1980-01-01 and a changed one keeps its date. The mark "read only" is ignored for now. Long names are not made; that of a changed file stays. The tree of the specification has short names and contents. A new name could take over a long name that a hostile disk left in front of a free place; another place is taken, if there is one.
