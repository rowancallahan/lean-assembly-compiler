<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Changing files: the plan
**A proposal. Nothing is built yet.** What is to be proved stands in `spec/Files.lean`; the structure `Right` at its end is the whole promise.

**One switch.** Every operation prepares what nobody can see yet, then writes **one sector** that switches from the old tree to the new one, then cleans up. The disk stays FAT32, and its meaning is what our proved reader says.

| | orders to the disk | if it stops here |
|---|---|---|
| 1 prepare | the content into free clusters, their chain into both tables; **flush** | old tree, some clusters lost |
| 2 switch | the sector with the directory entry: first cluster and size; **flush** | old or new |
| 3 clean up | the old chain becomes free in both tables; **flush** | new tree, some clusters lost |

| operation | the switch |
|---|---|
| `write`, also of a new file; `mkdir` | the entry |
| `append` | the entry. The whole file is copied, unless the new bytes fit into its last cluster: the table and the size cannot change in one write, and between them the file would be damaged |
| `delete`, `rmdir` | the entry is marked as deleted; the pieces of its long name go in step 3 |
| `rename` in the same directory, to a free name | the entry gets the other name |
| the directory is full | first an own switch: the directory gets an empty cluster, which changes no tree; then as above |

**What I would change in the proposal**
1. **The system must offer `flush`, not only read and write.** Without the flush between 1 and 2 a disk may write the entry first, and the file points to rubbish. SANDBOX needs to know this now.
2. **Free is not enough on a hostile disk.** Our reader reads a directory even if the table calls its cluster free, and two files can share clusters: a write or a freed chain would then change another file. So the library first walks the whole tree and refuses unless no cluster is used twice (`Sound`). After any stop the disk is still sound (`goes_on`): no repair is needed, but lost clusters stay lost until somebody frees them. Later: `sweep`, which does.
3. **No rename across directories, and none onto a file that exists.** Both need two sectors at once. Two entries for one file is a damaged disk: `fsck.fat` cuts one of them to 0 bytes. `mv` does it as a copy and then a delete: a stop between them leaves both files whole, never none. A directory does not move across.
4. **The free count in FSInfo is set to "unknown"**, which FAT32 allows, in step 1, and never touched again. A number would be wrong after a stop. `fsck.fat` then says "uninitialized" and exits with 0; with a wrong number it exits with 1.
5. **The first table counts**, as for our reader; both are written. In a stop they can differ, but only for clusters that nobody uses, or for an empty cluster at the end of a directory.
6. **Behind the end of a directory there can be old rubbish.** A new entry in the place of the end mark would bring it to life. So the next entry gets the end mark first: in the same sector, or in step 1.

**Assumed of the disk:** a sector is written wholly or not at all; behind a flush all earlier writes are there; without one, any of them in any order (`Stop`). A half-written sector matters only in the switch; there FAT32 has no answer. A disk that lies about flush breaks the promise.

**The price:** a changed file needs room for the old and the new one together. nano takes 1 MiB of input, so a file is limited to about 900000 bytes, and the size of a range too, by the map of used clusters.

**How others state it.** FSCQ (Chen and others, SOSP 2015): a condition for every crash state, and a disk that may keep unsynced writes. Its successor DFSCQ (SOSP 2017): crash states as trees. Yggdrasil (Sigurbjarnarson and others, OSDI 2016): every state after a crash must be one that the specification allows. `safe` is of this last kind. They keep a log; we have none, because other computers would not replay it: the price is point 3. The order "never point to what is not yet written" is known as soft updates (Ganger and Patt). From the papers' summaries, not read in full; nothing copied.

**The steps**
1. In Lean a function that gives the orders (`Library`), and beside it the nano program, a machine that asks for sectors like `drive`. `write` first, on disk images.
2. Tests: after every prefix, and after random subsets between two flushes, `fsck.fat`, mtools and our reader; two of three disks hostile; planted mistakes: a flush left out, the switch too early, only one table, the old chain freed first.
3. `delete`, `rename`, `mkdir`, `rmdir`, `append`. 4. The proofs: `inside`, `safe`, then the others; then that the nano program gives the same orders. 5. `cp mv rm mkdir touch`.

**To decide:** no clock, so a new file is dated 1980-01-01 and a changed one keeps its date. The mark "read only" is ignored. Long names are not made; that of a changed file stays. The tree of the specification has short names and contents, nothing about dates, marks and long names of others: is that enough?
