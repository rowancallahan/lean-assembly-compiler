<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The six texts mean what our Lean functions say

`Programs.sem` (`code/Calls86.lean`, for the sandbox by `code/sand86.py`) was an assumption. It is a theorem now.

    ./check.sh LEAN ../nano                                  # 9 minutes on 4 cores
    ONLY=SandCalls.olean code/sand86.sh OUT LEAN ../nano     # 15 minutes; all of sand86.sh does as well
    texts/run.sh OUT/texts OUT/sand86 ../nano                # the six theorems and `Use.lean`; `sys` takes 5 minutes and 6.8 GB
    texts/faults.sh OUT/faults OUT/sand86 ../nano            # one changed character in each text must be noticed

## Proved
For each program: `Sand.Bytes.semOf src comp x = some l → l = F.m x`, for every input `x` and every `comp`.
`src` is the bytes of the file that `sandbox/build.sh` compiles; the kernel compares them with the file (`text_is`).

| program | text | `F` |
|---|---|---|
| 0 sys | `sandbox/sys.lean` | `Sys` |
| 1 show | `sandbox/show.lean` | `Show`, made from the text by `run.sh` |
| 2 words | `sandbox/words.lean` | `Words` |
| 3 fat | nano's `drivers/nano/fat.lean` | `Fat` |
| 4 boxtables | nano's `boxtables.lean` | `Box` |
| 5 boxgates | nano's `boxgates.lean` | `Gat` |

`Use.lean`: `Texts.sem` is the field `sem` as it stands, and `Texts.programs` builds `Programs` without it.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.

The proofs are nano's proof tool's (`Testing/trialexport`): it translates each text, and the kernel checks that nano's reading of the bytes is the Lean function. No proof is written by hand.

## What this does not say
* Nothing about what the functions do. `Show.m` is only the text read by Lean; no theorem speaks of what it prints.
* Not that a compiled program gives an output at all: `sem` speaks only of the case that it does.
* `made` (nano's compiler gives these programs) is still assumed; `sandbox/made.sh` runs it and compares the bytes.

## Things to know
* `sys.lean` has `def over`. That is a keyword in the tool's Lean imports, so the Lean copy that `run.sh` makes says `«over»`: the same name. The bytes that nano reads are the file's.
* The reading of `sys` is checked pass by pass (`code/TextReads.lean`); in one step the tool needs more than 15 GB.
* `Progs` (`proofs/Does.lean`) asks nothing of program 1. So `six` in `code/Loaded86.lean` has an arbitrary function there, and the `sem` that `loaded_met`, `small_never`, `it_runs` ask for cannot be shown for `k = 1` with it. `Texts.ours` is a `Progs` for which it can. Changing `six` is not done here.

## The planted mistakes
All six are refused by the kernel at `same`, and it names the function: `go` (words), `seg` (boxgates), `far` (boxtables), `en` (fat), `dec` (show), `no` (sys).
Not every changed text ends like this. Two other changes (`133` to `135` in `boxtables`, `(0 - 13)` to `(0 - 12)` in `sys`) end with `deep recursion detected`: that only says that the proof does not go through, not that the texts differ.
