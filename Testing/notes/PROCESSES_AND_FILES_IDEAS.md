# Processes, memory, file rights: the owner's ideas (2027-01-01) and how they could be proved
Notes for the owner's design. Nothing is decided or built.

## Memory of processes
Owner: first each process gets a fixed box. Then beside it a shared store that a process can grow into, wiped before another one uses it; "better safe than sorry": it is fine to wipe and kill a program that we thought dead already.
**A piece of memory is always in one of three states:** clean (all 0, nobody has it), owned (by exactly one process), dirty (taken back, not wiped yet). The only ways: clean -> owned (given), owned -> dirty (given back, ended or killed), dirty -> clean (wiped).
Promises, for ever: (1) no piece has two owners; (2) the page tables of a process show its own pieces and nothing else; (3) a piece that is given is all 0. From these: nobody reads what another one left.
**Order when taking back:** stop the process, take the piece out of its page table, make the processor forget the old entry (TLB), then wipe. Devices must have let go of it, too (IOMMU).
**Wiped too early** is a matter of correctness, not of secrecy: the program loses its data. With the order above it cannot happen to a program that still runs, because it no longer has the piece. Killing one that lived: allowed, and said so to the one who started it.
Deadlock: two programs that both wait for more. Simplest: never wait; "no memory" is an answer.

**Fragmentation, and is a manager of virtual memory needed?** (the owner's question; they want to think about it more)
- If all pieces have one size (say 2 MiB, which the processor can map with one entry), scattered pieces do no harm: the page tables show them to the program as one block. So a list of free pieces is enough, and giving one is a few steps: take it from the list, write one entry.
- These are the **page tables**: the processor's own list of which memory a program sees and where it really lies; LeanBox has one set for each program already. "Yes" to a small manager: it keeps the list and the three states, and adds entries. "No" to the large things that Linux's has: no swapping to the disk, no memory promised that is not there, no copy on write.
- Waste: at most one piece for each program and kind of memory. Many tiny programs would want smaller pieces; two sizes then, later.
- Wiping costs most: about 0.1 to 0.5 ms for 2 MiB (a guess, to be measured); done while the machine is idle, so that clean pieces lie ready.
- Devices see real addresses, not the program's: a driver needs pieces side by side or the IOMMU, which maps them, too.
- Which piece: caches and hammered memory make the place matter (DEFENSE_AND_SAFETY_DESIGN_NOTES.md, 5b), so the list knows where each piece lies.

## Memory with several owners (LONG TERM; the owner: helpful sometimes, rare, perhaps very hard. Until then one owner for each piece; read only comes first)
- **Read only for all** (a font, a library, a file that many read): fairly safe. Nobody can change it, so nothing has to be said about who writes when.
- **Several may write:** the hard kind. "Exactly one owner" becomes "exactly the programs on the list of this piece"; each of them was given it by one who had it (`share:`). Wiped when the last one has let go. What one writes counts as known to all on the list, also for the rule "private data never reaches a sender".
- The core promises who can reach the piece, and no more. That two writers do not disturb each other is the programs' matter (locks); the core must never read a decision twice from there (double fetch).
- Between two programs on one processor core, messages by copying do most of this without it; for large pictures (a window drawn by a program) sharing is worth it: one writer, one reader.

## Is TLA+ needed?
Not for this. TLA+ describes systems as states and steps and checks small cases by computer; our proofs are states and steps already, in Lean, for all cases, and go down to the machine code, which TLA+ does not.
As long as the core runs on one processor core and is not interrupted in its work, only whole steps mix, and there is no finer interleaving to think about. seL4 proves it so.
Where the ideas of TLA help: "everyone who waits gets an answer some day" (liveness), messages between several programs, and several processor cores. In Lean there are Lentil and Leslie (TLA in Lean 4) and Veil (transition systems, with a search for small counterexamples; useful to find mistakes in a design before proving it). Licences and Lean versions to be looked at then. nano stays standalone; such a library would only be for LeanBox's designs, if at all.

## Rights of files
Owner: a whole partition for the big, important folders (safe mode); below that finer and looser rights; a table of where each file lies and who may do what, that nobody can edit and only some may see.
- Good, and it is what file systems do: each file has a number; one entry per number: owner, groups, rights, and its pieces on the disk. Names stand in folders and lead to the number. So the rights hang on the file, not on the name: a second name or a renaming does not go around them.
- Speed: the table is asked once, when a file is opened. Then the program has a handle, and each read looks only in a short list in memory.
- Pieces are whole blocks, not single bytes: the disk reads and writes blocks, and two files never share one.
- The table is written by the file manager only. It is checked against itself: no block belongs to two files.
- Two layers, as decided before: the core knows blocks and partitions (proved, the "nuclear option"); the file manager knows files. A mistake in the file manager can then mix up files inside its partition, never reach another one.
- To decide: does the core hand a program the blocks of an opened file (fast; the core must learn the list), or does each read go through the file manager (slow, simple; the core stays as it is)? Simple first.
- When rights are taken away while a file is open: the next request is refused (the owner's rule for expiring rights).

## DECIDED by the owner, 2027-01-01
1. **File locks, as Linux has them.** Open: on Linux they are mostly a request (flock, fcntl: a program that does not ask is not stopped). Proposal: here the file manager enforces them: many readers or one writer; who does not get the lock is refused at once, no waiting, so no deadlock; the lock ends with the program, also when it is killed.
2. **A new file starts with the rights of the folder above it.** Consequences to show the user: a file that is made in an open folder is open from its first moment. So "make with fewer rights" has to be one step, never "make, then close". Moving a file into another folder: keeps its own rights (as on Linux); to be confirmed.
3. Who may change rights: not answered yet; proposal: only the owner of the file.
4. **Two programs may read the same file at once**, if both have the right.
   (On point 2: Unix itself takes the rights of a new file from a setting of the user, umask; only the group can come from the folder. The owner's rule is the folder's rights.)

## Each file its own "virtual partition" (the owner's idea, for later)
The owner: a file is a collection of pages on the disk, with its own rights, in a table; **only if it is proved to be as safe as whole partitions; else whole partitions stay the main way.**
- It fits what is there: a right in LeanBox is already a partition OR a range of blocks (`r:100-199`, at most 8 of each), and the proof is about blocks. A file = a list of ranges. The check of each access by the core stays the same.
- **Same safety means:** (A) a program reads and writes only blocks in its list: the theorem that exists. (B) new: the lists are right. No block in two files; no block both free and in a file; the blocks of the table in no file; a block that is given to a file is wiped first (or reads as 0 until it is written). With (A) and (B) a file is as separate as a partition.
- (B) is the same theorem as for memory (clean / owned / dirty). One proof for both, if it is written for "pieces" in general.
- **Nothing is ever overwritten by growth:** a file that grows takes a block from the free list. No randomness needed. Pieces side by side if possible, for speed.
- What whole partitions have and this does not: their borders never change while the system runs, so a mistake in (B) cannot happen there, and a broken table loses one partition at most. So: partitions stay, as the outer wall; files inside them. Safe mode = one partition for one folder.
- Power cut: the table is never changed in place; a new copy is written, then one sector is switched (as our FAT32 commands do).
- Limits to look at: 8 ranges for a program now; a scattered file needs more, or is moved together when it is opened.
- Who changes the table: if the core, it must be proved with the core (more to prove, strongest). If the file manager, a mistake there mixes files inside one partition only. The owner's condition ("identical safety") asks for the first, or for a proved file manager.

**The promise for files, in the owner's words (2027-01-01):** nobody reaches a file that they are not allowed to; a file is a name that leads to a list of blocks; an access to a file only ever means blocks of that file; the same guarantees as for partitions. As sentences to prove, a draft:
1. Every block that a request about file F reads or writes is in F's list at that moment.
2. The request is carried out only if the program has the right for F at that moment.
3. No block is in two lists, or in a list and free.
4. A read past the end of the file is refused, also inside the last block: the rest of that block is 0 and is never shown.
5. A file that is deleted or cut while a program has it open: the next request is refused; a block goes to another file only after that, and wiped.
umask: the owner looks it up; until then a new file takes the rights of its folder.

## What to take from seL4 (the owner, 2027-01-01: their requirements could be good)
- **Memory: yes.** Theirs are the same three states: untyped (free) memory is one owner's, objects made from it never overlap, memory is cleared when it is taken back, and no free piece overlaps one in use. On top: integrity (nobody changes what they have no right to) and confidentiality (nobody learns it). Use the STATEMENTS as a list against which ours is checked.
- **Disk and files: no.** seL4's kernel knows no disk; drivers and file systems are ordinary programs there. But the sentences carry over if "frame of memory" is read as "block of the disk". So one theorem about "pieces" for both.
- Their proofs are in Isabelle and do not carry over; ours are written anew in Lean. Licence: GPL-2.0-only for most, so only on the GPL branches, with credit.
- What theirs leave out, and ours has to name as well: devices that write into memory by themselves (IOMMU), timing, the boot. Confidentiality and integrity are proved for 32-bit ARM and 64-bit RISC-V, **not for x86** (sel4.systems, documentation of the verified configurations).
