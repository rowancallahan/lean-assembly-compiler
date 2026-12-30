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
## One token away from a right program: `lexgen.py` (gate step `lexgen`)
Generated from Lean's own token table and nano's own words, so that nobody has to think of a token. `lexgen.py gate` takes a sample (about 1.5 min), `full` everything (hours), or one part (see the head of the file).
First findings (2026-12-29): `value_of%b`, a wrong VALUE (Lean has 34 tokens NAME%), `:=~~~a`, `a<-b`, `= a => e` read as `fun a => e`, names in front of the first def.
All 181 word tokens of Lean are refused by nano or are its own words. `fuzz/kw_probe.py` (gate step fuzz_lean) reads that table itself and tries every word as a let, a parameter and a def:
the 80 unnoticed trials of cm_82133b09.tsv in s85, s86, s87 are not a gap of the gate; its texts were not in the pool.
Parts since then: ops, deep, arms, types, auto, big (sizes, see `limits.py`), and for the compiler with `Bytes`: newbytes, built. The head of `lexgen.py` says what each does.
## All checks, one by one (results: `Testing/notes/ATTACKS.md`)
Order: `prep.sh`, `pool.py`, `gatepool.py`, `cc -O2 many.c -o many`, then
* `cmall.py OUT.tsv`: all 6,438 trials (hours); it goes on where OUT.tsv ends. `cmall_before.tsv`: before the new programs.
* `newpool.py`, then `NEW=cmall_before.tsv cmall.py OUT.tsv`: only the unnoticed ones, with the new programs. It needs the machine for itself: with other Lean processes beside it memory runs out.
* `reach.py`: does any program meet the case at all? `cover.py`: do the complete sets? `why.py`: `why.tsv`, a class of reasons per check that nothing meets.
* `lost.py OLD.x86 NEW.x86`: a new compiler against an old one that has been judged in full.
`limits.py`: the largest program per construct (`Testing/notes/COMPILER_LIMITS.md`).
## A compiler that frees lists
* `frees.py SEED COUNT [ROUNDS]`: random programs with `Buf` and `Bytes` lists; a block freed too early or twice shows as another value, a list lost per round as a stop for lack of memory. Both are failures.
* `freecontrol.py OUT SEED COUNT`: the control: with planted mistakes, and the compiler's own check of its frees switched off, `frees.py` must report wrong values.
* `stops.py`: 85 programs that once ran out of memory, and 2,992 forms of a list whose last use is one read.
* `bigtext.py`: every construct in texts of 8 KB to 1 MB, against the outcomes in `bigtext.txt`.
* `codecheck.py`: the checks behind the front end, with ordinary programs (`code.tsv`).
