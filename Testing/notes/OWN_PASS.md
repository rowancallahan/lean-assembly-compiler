# OWN_PASS: a buffer passed through a def (phase 1: cause and options; no proofs yet)

Branch `keep_round1_own`, base e40e515c. `def f (b : Buf) : Buf := b` called with a new buffer is refused. Prototype: `Testing/nano/v2self/own/pass_proto.patch`.

## 1. Cause: only the search

The syntax tree has no types. `Own.lean` guesses each slot's kind (word, owned buffer, read-only buffer) from the def's own body, then checks the guess.
A parameter that is only returned or passed on gives no evidence and is guessed to be a word (`o15`, `o45`, kind 3 → 0). A caller cannot correct it.

44 programs (`pass_gen.py`), all accepted by Lean. "Rules" = exhaustive search over all slot kinds with `OwnSpec.progOk`.

| programs | rules | nano now | prototype |
|---|---|---|---|
| 24: returned as is; in one or both branches of an `if`; in a pair (first, second, swapped, nested); through a fuel loop; through a `let`; through 3 defs; an output `List UInt8` | allow | refused | accepted, = Lean |
| 10: with evidence in the body, or with words | allow | accepted | same code |
| 8 aliasing programs (`X_*`) | forbid | refused | refused |
| 2: `f (o : List UInt8)`, `f (x o : List UInt8)` | – | refused by the PARSER (a lone first `List UInt8` is the input) | same |

## 2. What must change: `Own.lean` only

* `OwnSpec.lean` stays as it is. It is not trusted text: no headline or clean-stop statement mentions it; it links the ownership stage to the proof of Gen.
* The guess is already a black box in the proof (`o38_ok`, `o39_ok` hold for any state of the search), and the check runs after it. A wrong guess can only refuse a program, never let an alias through.
* No change to memory, freeing or `Spec/`.

## 3. Options

| | code | proof lines (estimate) | C, RISC-V / x86-64 | remarks |
|---|--:|--:|--:|---|
| **A. Run again with what the caller showed** | +38 −12 (built) | about 60, `OwnPProg` | **+2,576 / +4,724 B** (measured) | recommended |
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

| 1,100 random typed programs (`pass_rnd.py DIR 1 400`, `DIR 2 700`; variables reused at random, so aliasing is common) | |
|---|--:|
| rules allow: accepted before and by A / only by A / by neither | 202 / 123 / 4 |
| rules forbid: refused by both | 754 |
| rules forbid, accepted by both / only by A | 12 / 5 |
| accepted with a result other than Lean's | 0 |

* The 4: the NUMBER RULE refuses an unused `let p := bnew` (`def m … := let p := bnew; put [] 1` too, also without A). Not ownership; a separate small gap.
* The 12 + 5: a def such as `(b, b)` that nobody calls, whose parameter passes as a word. It never runs with a buffer. Same as today.
* All 1,601 files with a `def m` under Testing: 767 same code, 834 refused by both. `ALIAS_BUG.md`: `same_var`, `same_param` refused, `fresh2` same code.

## 4. Recommendation

A. Phase 2: apply the patch, about 60 lines of proof (`o47` / `o48` by induction, the extra argument of `o38` / `o39`), regenerate, keep `pass_*.py` as a regression test.
`SelfInPath.lean` probably needs one lemma by hand (the body of `o41` changes). Build time: 4 more small defs with certificates; not measured.
Buffer fields (`{ r with n := 3 }`): a def that returns an unchanged buffer inside nested pairs works (`rec3`); not tried on keep_round1_structnative itself.
