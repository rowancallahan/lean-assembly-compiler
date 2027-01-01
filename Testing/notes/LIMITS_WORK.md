# LIMITS: 244 constructors, 126 constant texts, one text up to 32,672 bytes. Saved, not applied, NOT GATED

`Testing/notes/LIMITS_WORK.patch` in commit 4c93b6802885377312ad76a7598241229345f6b6 (193 KB; taken out of the tree after it) is the whole work, 14 commits (30 and 31 December 2026), a series for `git am` on 7920b84a9058a214aa832ee47a35d7d266db16de. Tried: it gives exactly the tree that I had. What it does and why: the newest `PLAN_LIMITS.md`, which is in the patch.

    git checkout -b limits 7920b84a9058a214aa832ee47a35d7d266db16de && git show 4c93b6802885377312ad76a7598241229345f6b6:Testing/notes/LIMITS_WORK.patch | git am

## State
* On its own base the rules, the code and the proofs of the types and text stages are written. **Nobody has run the gate on it, and B2.bin and the other generated files are not in it.**
* A trial merge with the room check had one conflict, the comment in `why.lean.in` that numbers the stages: there 25 is "lists built" and 24 "more than 126 constant texts". Keep both.

## What is left
1. Merge with today's branch (tried against b303687a3): no conflict under `Nano/`. Six files have one: `NOTICE.md`, `WHY.md`, `accepted.h`, and `cases.txt`, `test.py`, `why.lean.in` of `Testing/nano/why`. No conflict does not mean that it builds: a check for a lone carriage return, `UInt8` and lists came in since.
2. Make everything generated anew: `self_S`, the certificates, B2.bin, the ARM and x86-64 compilers. The compiler grows by about 900 bytes (measured on the old base).
3. Write the new line numbers and texts of `why/cases.txt`, and the list of the step `stages`.
4. Build and test: `Joint`, root, the three machines, `enumnative` (with `many.py`), `optionnative`, `texts`, `why`, `stages`, `selfhost`, then the whole gate.
5. After it, only on the coordinator's word: C, fields read in place (`PLAN_LIMITS.md`, section 4). Way A, fields handed on, was written and taken out: commit 2a76f6a1d in this branch's history.
