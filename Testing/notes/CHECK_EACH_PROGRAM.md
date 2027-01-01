# The rule: each program is checked against Lean, and its label says so
Decided by the owner, 2027-01-01: "im going to check it each time is the plan"; "each program we compile with it we will just write if we checked it first".

How nano reads a text (about 6,000 lines of reading rules) is not proved in general, and the owner does not have to read those rules. Instead, for each program, Lean
proves that what nano read is the same function as Lean's own (branch keep_round1_rflcheck, `Testing/notes/RFL_CHECK.md`). Every compiled program has one of three labels:

| label | meaning |
|---|---|
| PROVED BY RFL | for every input, nano's reading = Lean's function; the proof of each def is `rfl` |
| PROVED AFTER REWRITING | the same statement, with a longer proof |
| ONLY TESTED | no such proof: compared on many inputs. The reading rules are trusted for this program |

The label belongs to exactly this text and these bytes (sha256 of both). After any change it is ONLY TESTED until checked again.
So the owner reviews: `Spec/` (1,215 lines on 2027-01-01, 868 without comments), and per program one short line per def.
State: 54 of 74 test programs proved (36 by rfl). One step, text → table, is computed and not proved unless the tool runs with `--text-in-kernel`; that is to become the normal way.

**Correction (same day).** Not yet true: in the last theorem for a program as the tool writes it today, the reading rules (about 5,800 lines) still stand in two premises, "no size limit of nano is reached" (`NoCap`)
and "enough memory" (`memoryNeeded`). In work: a last theorem without them: the run ends with Lean's answer, or with one of the named errors (too little memory, no room for the output).
