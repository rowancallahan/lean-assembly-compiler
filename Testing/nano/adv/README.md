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
## New forms, each with its own generator
All take `[PART [EVERY]]`; EVERY takes each n-th program. What nano accepts goes to Lean; the head of each file lists its parts.
* `optforms.py` (`a%b`, `(8 : UInt64)`, `if` with `[]`), `listforms.py` (lists taken apart), `textforms.py` (texts, characters), `bothforms.py` (the two together), `buildforms.py` (lists built with `::`, `++`, `[e]`; for a compiler that has them).
* `small.py KIND [OPS [EVERY]]`: ALL programs of a small grammar. `holes.py`: every two names or numbers replaced by `_`.
* `lexgen.py stray`, `every`, `names`, `pipes`: a word where none belongs, every token in front of every token, names one letter off a reserved one, `|`.
* `pairs.py [OUT.tsv [FEATURE]]`: every feature with every other one, and the table of accepted programs per pair. **A new form of nano: one line in `FEATS`, then run it.** It shows pairs that are never accepted, which no other set does.
* `fixed.py`, `fixed.json`: single programs that were hard to find, with Lean's answer; first in the gate step `lexgen`. `fixed.py add FILE.json` puts more in.
* `buildlimits.py`: how long and deep the forms that build lists may be.
## Lists that grow
`growforms.py`: `size` and `alive` (values around every block size, many lists at once), `end` (work memory to the byte: below the least only status -1 and no output), `huge` (beyond 2^21), `reuse`, `leak`.
At the end of every run the heap is walked: each block is in exactly one free list, that of its size, and one block is left, the output. (A lost list costs only 48 bytes, so `frees.py` no longer notices it.) Control: `COMP=` a compiler without frees (`memory/free/build.py` makes `plain`) must fail everywhere.
## Two compilers
* `lost.py OLD NEW` where most of the machine code is the same; `lostval.py OLD NEW [EVERY]` where it all differs: it runs both codes and compares values, each pair of codes once. `SETS=forms`: the new forms in place of the complete sets.
## Why a broken check goes unnoticed
`sample.py` (draws trials), `hunt.py` (programs around one check), `together.py` (breaks two checks at once), `hand.py` (hand-written programs), `witness.py` (a pack against all unnoticed trials). Results: `sixty.tsv`, `Testing/notes/ATTACKS.md`.
`wit_list.tsv`, `wit_front.tsv`: what `witness.py` found per trial (the second one is still growing: 692 trials).
`limitwhy.py`, `limitlist.py`: which table of the compiler ends each of `limits.py`' programs (`Testing/notes/COMPILER_LIMITS.md`).
