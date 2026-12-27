# OWN_PASS: a buffer passed through a def

Branch `keep_round1_own`, base e40e515c. `def f (b : Buf) : Buf := b` called with a new buffer was refused. Fixed by option A below:
the code is in `Own.lean` (`o46` to `o49`), the proof in `OwnPProg.lean`, the test in `Testing/nano/v2self/own/pass.py` (gate step `own`).

## 1. Cause: only the search

The syntax tree has no types. `Own.lean` guesses each slot's kind (word, owned buffer, read-only buffer) from the def's own body, then checks the guess.
A parameter that is only returned or passed on gives no evidence and is guessed to be a word (`o15`, `o45`, kind 3 → 0). A caller cannot correct it.

44 programs (now in `pass.py`), all accepted by Lean. "Rules" = exhaustive search over all slot kinds with `OwnSpec.progOk`.

| programs | rules | nano now | prototype |
|---|---|---|---|
| 24: returned as is; in one or both branches of an `if`; in a pair (first, second, swapped, nested); through a fuel loop; through a `let`; through 3 defs; an output `List UInt8` | allow | refused | accepted, = Lean |
| 10: with evidence in the body, or with words | allow | accepted | same code |
| 8 aliasing programs (`X_*`) | forbid | refused | refused |
| 2 (not kept): `f (o : List UInt8)`, `f (x o : List UInt8)` | – | refused by the PARSER (a lone first `List UInt8` is the input) | same |

## 2. What must change: `Own.lean` only

* `OwnSpec.lean` stays as it is. It is not trusted text: no headline or clean-stop statement mentions it; it links the ownership stage to the proof of Gen.
* The guess is already a black box in the proof (`o38_ok`, `o39_ok` hold for any state of the search), and the check runs after it. A wrong guess can only refuse a program, never let an alias through.
* No change to memory, freeing or `Spec/`.

## 3. Options

| | code | proof lines (estimate) | C, RISC-V / x86-64 | remarks |
|---|--:|--:|--:|---|
| **A. Run again with what the caller showed** | +38 −12 | +27 −14 in `OwnPProg` | **+2,576 / +4,724 B** (measured) | recommended |
| B. Hand the declared types to the search | about 100 (est.) | about 150 (est.) | 4 to 6 KB (est.) | one run only; `mC` and the statements about it get one more argument |
| C. Kinds that fit words and buffers | – | 1,000 or more (est.) | – | changes `OwnSpec` and the bridge to Gen; one def for both is not possible in Lean anyway |

**A:** if a def is refused because a buffer meets a parameter that was guessed to be a word, the run returns that parameter, and the stage starts again with it set to "owned buffer".
Programs accepted now pass in the first run, with the same code.

Measured on A (the prototype compiles itself to itself):

| | before | A |
|---|--:|--:|
| self-compile, RISC-V instructions, same text | 1,635.8 M | 1,638.9 M (+0.2 %) |
| least memory of the self-compile | 385 MiB | 289 MiB (each run releases its buffers) |
| 50 / 100 / 200 defs that only pass a buffer on (one run per def) | refused | 58 / 180 / 682 M instructions |

Tests (compiler `B2` under qemu, Lean as the oracle; "rules" with declared `Buf` parameters never words):

| 1,100 random typed programs (two seeds; variables reused at random, so aliasing is common) | |
|---|--:|
| rules allow: accepted before and by A / only by A / by neither | 202 / 123 / 4 |
| rules forbid: refused by both | 754 |
| rules forbid, accepted by both / only by A | 12 / 5 |
| accepted with a result other than Lean's | 0 |

* The 4: the NUMBER RULE refuses an unused `let p := bnew` (`def m … := let p := bnew; put [] 1` too, also without A). Not ownership; a separate small gap.
* The 12 + 5: a def such as `(b, b)` that nobody calls, whose parameter passes as a word. It never runs with a buffer. Same as today.
* All 1,601 files with a `def m` under Testing: 767 same code, 834 refused by both. `ALIAS_BUG.md`: `same_var`, `same_param` refused, `fresh2` same code.

## 4. Bound and worst case

* Every rerun sets one more parameter to "owned". The stage makes at most 1,000 runs (`o47`, fuel); after that it refuses the program. Proved: an
  accepting answer means that one run passed the check (`o47_run`, `o41_sound`). That a rerun never finds the same parameter twice is by reading the
  code, not proved; if it did, the fuel would end it with a refusal.
* One run finds one parameter, so the time grows with (parameters found) × (size of the program). Native x86-64:

| program | time |
|---|--:|
| 500 defs that only pass a buffer on | 0.45 s |
| 1,000 such defs (refused: one run too few) | 2.2 s |
| nano's own source (0.28 s) with 1 / 20 / 100 such defs at its end | 0.32 / 0.95 / 3.6 s |
| 300 / 3,000 lines with 20 such helpers called from one def (without them) | 0.05 / 0.46 s (0.02 / 0.14 s) |

  So about 33 ms per parameter in a program as large as nano, and about half a minute in the worst case there (1,000 runs; computed, not measured).
  Programs accepted before need no rerun.

**Found later (fixed on keep_round1_own2):** the first version still refused a def that binds the result of such a helper and then uses it as a buffer,
`let (c, k) := f b n; k + bsize c`. The search raised `c` to "buffer" because of its use, while its value was still a word, so the check failed before a caller
could show the buffer. Now a `let` slot is raised only if its value is a variable (`o16`, kind 3 = open; `o50` closes what is left): +652 B, one more proof line.
The random programs had missed it: they rarely bound such a result outside `m`. They do now, and the test reports every program that the rules allow and
only this stage refuses: none in 1,300.

Build time, cold, `Joint JointLean CleanStop JointAccept`: 468 s before the ownership change, 459 s with its first version (one run each: noise).

**One run that finds all parameters at once: not built.** Defs are checked first to last, but the information goes from a caller back to earlier defs, so a chain
gives one link per run. And a run returns one number, because only then its buffers (about 100 MB) are released. Both would need changing: my estimate is 60 to
80 lines and 4 to 6 KB. If the time ever matters, option B (section 3's table: declared types handed to
the search, about 100 lines of code and 150 of proof, 4 to 6 KB, all estimates) is the better change: more work, but no reruns at all.

## 5. The test (`pass.py`)

37 programs must be accepted with Lean's output, 10 aliasing programs must be refused, 200 random programs are compared with the rules and with Lean,
on RISC-V, ARM and x86-64. Self-test: with the final check removed from the compiler, all 10 and many of the random programs are reported (99 of 200, 83 of
them with a wrong output, in the first version). It also found that `alias/same_var.lean` tested nothing any more: the number rule refused its `let b := bnew`. It uses `bpush bnew 3` now.
