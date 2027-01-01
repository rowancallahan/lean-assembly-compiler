# How `starts` and `serves` get proved
Both are statements so far (`One.lean`). Here is the way, in steps; what is done is marked.

**The gap.** Every theorem about the base says "or it stops", without a reason. The two promises want the reason: the disk failed, it is gone, or a program of nano has too little memory.

1. **The reasons, in the model. Done.** `Firm` (proofs/Disks.lean) gets two sentences, `sick` and `gone`: an answer to a read or write that is not 0 gives `sick`; an answer to the question for our disk that is not 0, or names another place, gives `gone`. `Progs` (proofs/Does.lean) gets `poor k x`: a program that does not end with 0 gives `poor`, or its output was empty. If nothing is said of the three, they are always true, and all is as before. nano's code says 1 also for an empty output; that the three programs behind the prompt never have one is proved (`gives`, proofs/Gives.lean).
2. **Each stop names its reason. Done:** `tread` (proofs/March.lean), for all sixteen kinds. In the theorems about records (`Done`, `Did`, `Asked` and their like) "it stops" becomes "it stops, and `sick`, `gone`, `poor`, or the record was no good one" (`Odd`, `Ill`: a piece does not lie in the memory, two pieces overlap, no such disk).
3. **`sys` gives only good records. Done while a command runs:** `run_sized` (proofs/Sized.lean); so a stop there is the disk gone, or too little memory: `blame` (proofs/Blame.lean). `sys` itself reads no block there, so an error of the disk never stops the machine while a command runs. The rounds from Enter to the first step of the program are still to do.
4. **One round for each case**, no machine: `Deal.Rounds` (proofs/Deal.lean), thirteen statements. SIXTEXTS proves these. For `starts` most is there: `typed_starts` (Starts.lean).
5. **Onto the run. Done for `serves`:** `Believed.serves` (Serves.lean), with `Deal.Rounds` as its only open hypothesis. What it needed:
   - `Hist` (proofs/Disks.lean), `flow_hits` (Hits.lean): what has gone wrong is counted from step `m` up to now, so an error excuses only what comes after it; and a run without an end gets there.
   - `lap` (proofs/Lap.lean): one round, record after record, up to the next process, the next round, or the stop and its reason.
   - `sprung` (proofs/Sprung.lean): when `sys` stands in phase 8, a process has come back out of ring 3, and its context is the one that it left. `settled_on`: our disk is one that was there, a whole one. Both go along with the machine (`Head`, proofs/March.lean).
6. The time limit, Ctrl+C, and the end of a command: the rounds 11, 12, 19. Done on the run, too (`Believed.over`), from the same thirteen.

7. **The way back. Done:** whatever process goes on, `sys` gets to it again (`Later` in One.lean, `returns` in proofs/Returns.lean). `serves` begins where `sys` stands at the head of a round with a process that has come back, and `starts` and `serves` both end with a process that goes on; without this nothing said that a run gets from one to the other.

Still open: the thirteen, and `starts`.

Then `promises : Believed .. → Promises ..` in One.lean, and the planted systems stay.
