# File systems: what to read, and the stand-in for now
The owner, 2027-01-01: wants to read up on file systems, to be able to put in others later (btrfs and so on); until then **a very small one with atomic operations, slow is fine, so that things can be tested**.

## 1. Can another one be dropped in later? Yes, if this line is kept
| layer | knows | who |
|---|---|---|
| core | blocks: who may read and write which; `flush` | proved, never learns what a file is |
| **file manager** | files and folders; gives a program rights to single files | a program in the box, one per file system |
| programs | the operations below | anything |

Changing the file system means changing the file manager. The core and its proofs stay. What does not fit: a file system that wants more from the disk than read, write, flush (several disks as one, as btrfs can) needs more from the core.

**The operations (proposal, for the owner to change):** `look` (kind, size), `list`, `read` a part, `replace` a whole file, `append`, `make` a folder, `remove`, `rename`. Each one **happens wholly or not at all**, also when the power fails; after it says "done", it stays. No writing into the middle of a file at first: `vi` and most tools replace the whole file.

## 2. The stand-in: what we have
FAT32, with our own commands (branch keep_round1_sandbox, `FILES.md`): save, append, copy, rename, delete, folders; each switches from the old tree to the new one with ONE sector; proved for the Lean function, for disks with 512-byte blocks. Any computer can read the disk. Gaps:
1. no move into another folder in one step, and no rename onto a file that exists (two sectors would have to change at once). Editors save exactly so: write a new file, rename it onto the old one; here `replace` does that job;
2. it trusts the disk to write each physical sector wholly or not at all;
3. slow: the whole tree is checked before each change;
4. not yet offered to programs: today these are commands that are typed.

For tests that is enough; 4 is the work to do (with `vi`). A small one of our own, made for proofs, can come behind the same operations: a tree that is never written over, and one root block in two copies with a number and a checksum. That gives all operations in one step, also 1, and it is the idea of btrfs without the rest.

## 3. The main question when reading: how does it survive a power cut?
| way | idea | examples | price |
|---|---|---|---|
| order of writes | prepare, then switch one sector | ours on FAT32 | only changes that fit in one sector |
| log (journal) | write down what you will do, then do it, replay after a cut | ext4, xfs; FSCQ | everything important is written twice |
| copy on write | never write over what is in use; a new root at the end | btrfs, ZFS, littlefs | pieces get scattered; finding free space is the hard part |
| read only | no changes | squashfs, erofs | for packages and the system itself: very good |

## 4. Size (all C files and headers, counted today; Linux but for littlefs)
| | lines | | lines |
|---|--:|---|--:|
| minix | 2,587 | f2fs | 57,262 |
| squashfs | 7,419 | ext4 | 111,457 |
| littlefs (BSD-3-Clause, for small devices) | 7,670 | **btrfs** | **172,571** |
| fat | 9,166 | xfs | 228,695 |
| erofs | 9,498 | ext2 | 9,830 |

btrfs can be run as C in the box one day, but hardly be proved. Linux's file systems are GPL-2.0 and lean on the rest of the kernel (its cache of pages above all).

## 5. Reading, in this order
1. *Operating Systems: Three Easy Pieces* (free, ostep.org), the chapters on files, on a simple file system, on crash consistency, on log-structured file systems: the best beginning.
2. littlefs, `DESIGN.md` in github.com/littlefs-project/littlefs: a small copy-on-write one, explained step by step.
3. FSCQ (Chen and others, SOSP 2015): the first with a machine-checked proof that it survives crashes; shows what a specification looks like. Then DFSCQ (SOSP 2017): what "saved" has to mean. Yggdrasil (OSDI 2016): every state after a crash is one that the specification allows; ours is of this kind.
4. btrfs: the page on its design in its documentation (btrfs.readthedocs.io), only for the ideas: trees, checksums, snapshots.

## 6. Decisions for the owner, later
1. The list of operations in section 1.
2. Writing into the middle of a file: needed (databases) or not?
3. Checksums over the contents, so that a bad disk is noticed?
4. Snapshots: the old tree stays and can be looked at; nearly free with copy on write.
5. Who owns a file: **decided 2027-01-01: users and permissions as on Linux, later** (LONG_TERM.md 22). So the file system has to store owner, group and mode; FAT32 cannot.
6. Capitals and small letters: different (POSIX) or the same (FAT)?

## 7. CHANGE LATER (the owner asked to be reminded, 2027-01-01)
For now a C program such as `vi` gets its file **whole**: the C library reads it into memory when it is opened and replaces it in one step when it is saved. To be changed when the real file system is chosen, or when programs can talk to each other, whichever is first: then a program asks the file manager for parts. Limits until then: a file has to fit into the program's memory; two programs cannot share a file that changes.
**Remind the owner** when they bring their decision on the file system, and when processes and messages are begun.

## 8. Paths (talked about with the owner, 2027-01-01; a proposal)
A path is looked up ONCE, when a program gets its rights; from then on the program has the file, not the path, so a renamed folder cannot lead it to another file. No links to other paths (symbolic links) in the first version. What a path means has to stand in the spec; today it is our proved FAT32 reader.

## 9. Safe mode: a folder is a partition (the owner's idea, 2027-01-01)
"lock certain folders to certain disk regions in "safe" mode"; "so the folder is a disk partition". Certain folders (system, private, downloads) are each a partition with a file system of its own. "May read this folder" is then "may read these blocks", which is what the core proves today: no file system has to be trusted for it, and each folder may have another kind.
Price: fixed sizes; a move between two of them is a copy and a delete; the list of partitions is changed by nobody but the trusted part (today: the table that is written on another computer, `limit` in spec/Sandbox.lean).
Open: how the list names them (a path → a partition, as mounting does on Linux), and who may make a new one.
**Two levels** (the owner, same day): "other more granular permissions we can try other tricks for, but we need a nuclear option to allow for hardcore safety". So:
* *Hard:* partitions, enforced by the core, proved. Chosen at the start, no exception at run time. It must never depend on the fine level, nor be switched off by it.
* *Fine:* single files, users, `rwx`, by the file manager INSIDE a partition. May have mistakes; the worst is that a program gets another file of the same partition.
**Permissions that expire** (the owner, same day), for files and for users. Three kinds, easiest first: until the program ends (so it is today: nothing is left after a command); until the next restart; until a time. The last needs a clock that nobody can set back: the computer's clock can be changed in the firmware's menu and runs wrong after an empty battery. So: remember the latest time seen, on the disk; if the clock is before that, what expires counts as expired. And it has to be decided what happens to a program that is running at that moment: **decided by the owner: "just refuse next request is all".** What it has read already stays in its memory; a request that has begun is finished.
