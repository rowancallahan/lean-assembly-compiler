# adv: adversarial programs against the meaning of nano's rules
The proofs take nano's rules as given; only a comparison with Lean finds a rule that does not say what Lean means.
`sh prep.sh` then `python3 adv.py SEED SECONDS [NAME.x86 ..]` (default: optionbuild.x86 memory.x86): valid programs from the attack lists
(corpus.json) are changed in 1 to 3 places; what nano accepts must be accepted by Lean, with the same values on five inputs.
Findings: w/SEED/found.txt. nano runs natively on x86-64 (about 4 ms), Lean takes most of the time.
Controls: the compiler of 401f5d52 (`deriving` on a sum with fields) fails within 90 s, that of 93cbab04 (open numbers) within minutes.
First finding, 2026-12-29: `deadarm.py`, a field of the wrong type in the arm after `let q : Option B := none`.
share.json: 141 programs of Testing/nano/memory (one list under several names), taken 8 times, so that a wrong sharing rule shows as a wrong value.
"slow" counts programs that Lean cannot run (time, recursion): they are not judged.
## Would the attacks notice a mistake?
`python3 pool.py` (once), then `python3 cm.py SEED SECONDS`: breaks one comparison of the compiler's own source at a time (always true / always false),
compiles the compiler with itself (0.35 s) and runs the pool of 3,930 programs through the broken one. A proxy for a mistake in a RULE: the proofs would catch it in the code.
cm_82133b09.tsv: 906 trials on the version 82133b09 (line, def, test, forced value, result, newly accepted). About 40 % went unnoticed; not every one is a gap (a second check may cover it).
