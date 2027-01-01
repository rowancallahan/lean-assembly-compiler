# How `starts` and `serves` get proved
Both are statements so far (`One.lean`). Here is the way, in steps; what is done is marked.

**The gap.** Every theorem about the base says "or it stops", without a reason. The two promises want the reason: the disk failed, it is gone, or a program of nano has too little memory.

1. **The reasons, in the model. Done.** `Firm` (proofs/Disks.lean) gets two sentences, `sick` and `gone`: an answer to a read or write that is not 0 gives `sick`; an answer to the question for our disk that is not 0, or names another place, gives `gone`. `Progs` (proofs/Does.lean) gets `poor k x`: a program that does not end with 0 gives `poor`, or its output was empty. If nothing is said of the three, they are always true, and all is as before. nano's code says 1 also for an empty output; that the three programs behind the prompt never have one is proved (`gives`, proofs/Gives.lean).
2. **Each stop names its reason. Done:** `tread` (proofs/March.lean), for all sixteen kinds. In the theorems about records (`Done`, `Did`, `Asked` and their like) "it stops" becomes "it stops, and `sick`, `gone`, `poor`, or the record was no good one" (`Odd`, `Ill`: a piece does not lie in the memory, two pieces overlap, no such disk).
3. **`sys` gives only good records. Done while a command runs:** `run_sized` (proofs/Sized.lean); so a stop there is the disk, or the disk gone, or too little memory: `blame` (proofs/Blame.lean). The rounds from Enter to the first step of the program are still to do. In words: Neither `Odd` nor `Ill` for each output of each phase, as `Fit` (Blind.lean) and `Fine` (Neat.lean) are proved.
4. **One round for each case**, no machine: proofs/Deal.lean. SIXTEXTS proves these. For `starts` most is there: `typed_starts` (Starts.lean).
5. **Onto the run.** From step `m` on, up to the first time `N` that a process goes on (or the prompt is back, or the machine has stopped): `sick` is read as "between `m` and `N` an answer was an error", so the excuse lies before the answer that it excuses. That `N` exists comes from the same theorems with `sick` read as true.
6. The time limit, Ctrl+C, and the end of a command: the rounds 11, 12, 19.

Then `promises : Believed .. → Promises ..` in One.lean, and the planted systems stay.
