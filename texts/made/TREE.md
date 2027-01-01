<!-- SPDX-License-Identifier: GPL-2.0-only -->
# `made` without nano's lexer and parser

**Done for five of the six: `words`, `boxgates`, `boxtables`, `fat`, `show`** (section 4). Not `sys`. The rest of this page is from before that and says why.

**Idea.** Start the compiler at the program tree `p` of the text, not at the text.

## The tree is already proved to be the text's
`pOf src = some p` (nano's reference reader) is what our `sem` proofs get, in the kernel, for all six texts. By definition it gives `ParsesProgram ts p` and `numOkP p`. So nothing has to be believed about how the tree came from the text.

Run natively (not proved), for **all six**: `serialize p` = the words of the compiler's own parser, and the translator on `serialize p` gives exactly the bytes of `NAME.x86`.

## 1. Is there a lemma in nano that takes `p`?
Not for the whole result. The lower ones take `p`: `gen_HDM`, `host_ok`, `out_le`, `dbStage`. Those above take the text:

| to restate with `p` and `a = serialize p` | file | about |
|---|---|--:|
| `genOKG_x86` | `Testing/x86/X86K/XTop.lean` | 65 lines |
| `run_ok`, `run_room` | `Nano/Main/TopOn.lean` | 65 lines |
| `run_cap`, `C_outcome_g` | `Nano/Main/CleanStop.lean` | 55 lines |

In them `mC src` becomes `C.g41 c (serialize p)` and `gen src` becomes `C.e126 [] (serialize p)`. `LinearK p` is needed; today it comes from the ownership stage `o41`, but it is a check on the tree (`OwnSpec.progOk`) with the slot kinds given, which the kernel does in seconds. The kinds are found by a search outside.
Done: `FromTree.lean` (`Apache-2.0 OR GPL-2.0-only`, so it can move into nano). Nothing of nano is changed.

## 2. Measured in the kernel (seconds, peak GB; about 2.1 GB is Lean itself)
| stage | words | boxgates | boxtables |
|---|--:|--:|--:|
| tree: `progOk`, `serialize` | 1, 2.1 | 2, 2.2 | 3, 2.4 |
| generator `e70` | 5, 2.9 | 50, 10.2 | killed above 13.5 |
| `e72` (can be replaced by a plain `all`) | 3, 2.5 | 23, 6.7 | not run |
| translator `e124` (tree form) | 8, 3.0 | 41, 6.7 | 59, 8.3 |
| `o41`, no longer needed | 23, 6.2 | killed above 13.5 | killed |

So: `words` takes about 17 s and 3 GB instead of 85 s and 6.2 GB; **`boxgates` fits** (the stages only: no theorem yet). `boxtables` and larger stop at the generator `e70`.
For them `e70` needs a tree copy as the parser has (`gen_sparse.py` on `Nano/Codegen/Gen.lean`; effort not looked at). `e124` grows by about 0.5 GB per 1000 bytes of code: by that (extrapolated) `fat` is at the limit and `show`, `sys` need the translator cut into pieces too.

## 3. Proposal to SANDBOX: `Programs.made`
`MadeTree` is in `FromTree.lean`. The change:

| file | today | then |
|---|---|---|
| `code/Calls86.lean`, field `made` (through `sand86.py`) | `compileNanoX86 (SrcC.mk (src k)) = some (comp k)` | `X86K.MadeTree (src k) (comp k)`; `import FromTree` |
| `code/Sand86.lean`, `called` | `C_outcome_release_x86K (src k)` | `X86K.C_outcome_tree (src k)` |
| the same | `obtain ⟨p, hp⟩ := parsed (hP.made k hk)` | `obtain ⟨p, hp, -⟩ := hP.made k hk` |

Tried in a scratch copy of `OUT/sand86`: `SandCalls.lean` and `Sand86.lean` (41 theorems) check with these edits. **Not tried:** `Loaded86`, `Claims86`, `Press86` and the others that state `made` as a hypothesis of their own. Their statements change the same way. `sem` stays.

## Choice
Tree way: `boxgates` now fits, and no tree copy of lexer, parser or ownership stage; but ~200 lines in nano and a changed `made`. Lexer way: `made` stays, but lexer, `o41` and the generator all need tree copies before `boxgates` fits. I would take the tree way.

## 4. The theorems

    sandbox/build.sh OUT ../nano
    texts/made/tree.sh OUT/tw sandbox/words.lean OUT/s/words.x86 ../nano ../membound
    texts/made/tree.sh OUT/tg ../nano/Testing/programs/drivers/nano/boxgates.lean OUT/s/boxgates.x86 ../nano ../membound
    texts/made/tree.sh OUT/tb ../nano/Testing/programs/drivers/nano/boxtables.lean OUT/s/boxtables.x86 ../nano ../membound    # fat: the same
    STEP=12 texts/made/tree.sh OUT/tsh sandbox/show.lean OUT/s/show.x86 ../nano ../membound
    RUN=tree.sh texts/made/faults.sh OUT/tf sandbox/words.lean OUT/s/words.x86 ../nano ../membound

* `Made.made : MadeTree src program`, with `src` the bytes of the text and the code in `program` the bytes of `NAME.x86` (both compared with the files by the kernel).
* `Made.outcome`: every correctly started run of these bytes on Kraken's model stops with status -1 if the work memory is too small, and else ends with `Txt.m input` (the text as Lean reads it) if that fits the output block, or stops with status -2 at a list limit.
* Axioms: `propext`, `Classical.choice`, `Quot.sound`.

The loops of the width pass (`g52`), the generator (`g39`) and the translator (`e122`, `e123`) are cut into pieces, one theorem and one file each, with the states written out (`GenSteps.lean`, `TrSteps.lean`, `Split.lean`, `Join.lean`; the generator's cut is BOXLINK's way). So the memory of one piece is free before the next. `JOBS` files run side by side, default 2.

| | bytes of text, of code | files | largest file | wall time |
|---|---|--:|--:|--:|
| `words` | 534, 2080 | 31 | 2.1 GB | under 2 min |
| `boxgates` | 2148, 9745 | 54 | 3.1 GB | about 3 min |
| `boxtables` | 3429, 12064 | 71 | 3.5 GB | about 4 min |
| `fat` | 5613, 20012 | 102 | 5.0 GB | about 7 min |
| `show` (`STEP=12`) | 8489, 30771 | 149 | 7.0 GB | about 25 min |

(3 side by side, `show` 2, on 4 cores; `show` with the default `STEP=25` has a piece of 8 GB.)

`sys` (26727 bytes, 90091 of code) is **not done**. Measured on it:

* the reading of the text passes (`TreeRead`, pass by pass: 307 s, 6.6 GB);
* the generator takes 4825 steps and its output has 11856 entries; 10 steps on nano's lists need 6.9 GB, so the pieces of section 4 do not work;
* it needs the generator over trees. `gen_sparse_gen.py NANO OUT` writes that copy (39 functions), with a proof for each that it is the same function; **the proofs do not all check yet**: `g28`, `g35`, `g36` fail (kernel out of memory, or the tactic does not finish the goal), and functions that call them. `sys_wip.patch` is the wiring into `tree.sh` that goes with it; untested.
* the translator's pieces were not tried on `sys`.

**Idea for the open proofs (not tried; left here).** Do not prove the copies with tactics. A Lean metaprogram takes each function of nano's generator, rewrites its body bottom-up (`A.val` moved outwards through calls, `if`, `let` and pairs) and builds the proof of `C.gN (A.val s) = A.val (gN s)` with it, without steps that only the kernel's unfolding justifies. It may not be enough.

Sections 2 and 3 are from before the cut.

## What it says less than `made` did
**Not** that `compileNanoX86` gives these bytes. Only: they are nano's generator and translator on the tree that nano's reference reader gives for the text. What the bytes do is proved (`C_outcome_tree`); that the compiler as a program would write them is not.
