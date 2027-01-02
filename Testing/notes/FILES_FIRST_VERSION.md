# Files in LeanBox, the first version: a draft for the owner to change
**The owner, 2027-01-01: a bad but proven version may be built first, if it is without opinions, flexible and super basic; they shape it afterwards.** So the proposals below are only for that version. The promises are shown to the owner before they are recorded. Reasons and later ideas: PROCESSES_AND_FILES_IDEAS.md, FILE_SYSTEMS.md.

## How it feels
```
r:notes.txt cat notes.txt             may read this file, nothing else
w:notes.txt keys: screen: vi notes.txt    may read and replace this file
r:project/ mpy project/main.py        may read everything in this folder
```
The rights are typed, as today. New: a name instead of a partition or blocks.

## What is there already
- A check of every read and write against a list of blocks (proved).
- Six file commands on FAT32: save, append, copy, rename, delete, folders; one switch for each, so old or new after a power cut (proved for the Lean function; the nano program is tested against it). FILES.md on keep_round1_sandbox.
- C programs that read files by name from a partition they may read.

## What is new
1. The system looks up the name when the line is typed and gives the program the blocks of that file. Proof: these blocks are the file's and nobody else's.
2. A request "here is the whole new content of this file": the system writes it into free blocks and switches. The program never writes to the disk itself, so a mistake in it cannot harm another file.
3. More than 8 pieces for one program (files that are scattered, folders).

## Sentences to prove (draft)
1. A program reads only the bytes of the files it was given; the rest of a file's last block reads as 0.
2. Only files with `w:` change, and each one wholly or not at all, also when the power fails.
3. All other files stay as they are.
4. A refused request changes nothing.

## Decided by the owner (2027-01-01)
Locks as on Linux; a new file takes the rights of its folder; two programs may read one file; big folders can have a partition of their own; no finer way of rights unless it is proved as safe as partitions.

## The super basic version
Only: `r:NAME` and `w:NAME` for single files on a FAT32 partition, typed at the start; read, and replace the whole file. No folders as rights, no new files, no links, no users, no locks (one program at a time).
**Kept apart, so that it can be changed later,** each behind one definition: (a) name -> list of blocks (FAT32 today, another file system or a table with rights tomorrow); (b) who may do what (typed today); (c) how a save is stored. The core and the promises speak of "the blocks of this file" only, never of FAT32.

## Open; until the owner says otherwise, the proposal holds
| | question | proposal |
|---|---|---|
| 1 | FAT32 first, or a small file system of our own at once? | FAT32: it exists, and any computer can read it. It cannot store who may do what, so the typed rights are all there is until then |
| 2 | May a program make NEW files? | only inside a folder given with `w:` |
| 3 | `r:project/`: also the folders inside? | yes |
| 4 | Links? | none in the first version |
| 5 | Is it enough to replace a whole file? | yes for vi, Python, TeX; a database needs more, later |
| 6 | Largest file? | what fits into the program's memory |
| 7 | A name with a space, `..`, capitals? | `..` refused always; capitals count as FAT does; spaces later |
