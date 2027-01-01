# Processes, memory, file rights: the owner's ideas (2027-01-01) and how they could be proved
Notes for the owner's design. Nothing is decided or built.

## Memory of processes
Owner: first each process gets a fixed box. Then beside it a shared store that a process can grow into, wiped before another one uses it; "better safe than sorry": it is fine to wipe and kill a program that we thought dead already.
**A piece of memory is always in one of three states:** clean (all 0, nobody has it), owned (by exactly one process), dirty (taken back, not wiped yet). The only ways: clean -> owned (given), owned -> dirty (given back, ended or killed), dirty -> clean (wiped).
Promises, for ever: (1) no piece has two owners; (2) the page tables of a process show its own pieces and nothing else; (3) a piece that is given is all 0. From these: nobody reads what another one left.
**Order when taking back:** stop the process, take the piece out of its page table, make the processor forget the old entry (TLB), then wipe. Devices must have let go of it, too (IOMMU).
**Wiped too early** is a matter of correctness, not of secrecy: the program loses its data. With the order above it cannot happen to a program that still runs, because it no longer has the piece. Killing one that lived: allowed, and said so to the one who started it.
Deadlock: two programs that both wait for more. Simplest: never wait; "no memory" is an answer.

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
