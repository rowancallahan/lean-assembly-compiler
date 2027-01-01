# Input and output in pieces

A proposal for the owner, 2026-12-31. A trial with three tools runs, two of them proved; nothing in `Spec/` changes. **M** = measured, **E** = my estimate.

**In short:** a step can be an ordinary nano program: old state and a piece of input in, new state and a piece of output out. This works with today's compiler and today's `Spec/`. The limit of 1 MiB then holds for each step, not for the whole input. New are one theorem above the headline and a loop in the caller. I recommend this, and to leave a state that stays in memory between steps for later.

## The program and the claim

Three functions, checked by Lean in [streaming.lean](streaming.lean):

    structure InPieces (S : Type) where
      start : S
      step (s : S) (piece : List UInt8) : S × List UInt8
      fin (s : S) : List UInt8
    def InPieces.from' (M : InPieces S) (s : S) : List (List UInt8) → List UInt8
      | [] => M.fin s
      | p :: ps => (M.step s p).2 ++ M.from' (M.step s p).1 ps
    def InPieces.Does (M : InPieces S) (f : List UInt8 → List UInt8) : Prop :=
      ∀ pieces, M.from' M.start pieces = f pieces.flatten

`Does` is the claim: **for every way to cut the input, all outputs together are what `f` gives for the whole input.** `f` is the `spec` that each tool has today. `does_of` (proved) says that it is enough to look at one step: give `rest s x`, what still comes out in state `s` if `x` is still to come, and show `rest s (p ++ x) = output of the step ++ rest s' x`. The file has an example that meets it, and one that does not.

It does not say *when* output appears: a step that keeps everything until the end meets it too. For endless inputs that needs a sentence of its own.

## One nano program for the three functions

As built for the trial. Input: the arguments, a byte (1 if the input has ended), the state, the piece. Output: what comes out, the new state, the exit status. An empty state means the start. The caller's loop:

1. Call with an empty piece, so that wrong arguments are refused before anything is read.
2. Read up to 64 KiB, or what is there. Call with the state and the piece. Write the output, keep the new state.
3. At the end of the input call once more with the byte 1, write the output, take the exit status.

**If a step stops, it gets half the piece.** The reasons: -1, not enough memory; -3, the output does not fit (coming with the next change of the compiler); -2, a list is full, with a compiler whose lists do not grow. The caller still has the old state and has written nothing: `CleanStop.lean` proves for -1 and -2 that a stopped run changes nothing outside the work block, and -3 must keep that. If one byte is too much, the caller stops with a message.

**Memory:** the caller owns input, output and work block and gives the same ones to each step. `StartCorrect` asks only that the work block is there, not what it contains, so nothing has to be cleared. nano keeps no memory between steps.

**Cost (M, RISC-V instructions):** `keys`, which has this form, takes 128 for a call without keys and about 580 for each byte; `wc` takes 188 for each byte. So the call does not matter with pieces of 4 KiB or more. The state is read and written once per step, about 100 for each byte (E): with 64 KiB pieces, a state of 1 KiB adds about 1 % to `wc`.

## The trial

`Testing/programs/cli/steps/`: `wc`, `tr` and `expand` as steps, 20 to 40 lines each on top of the old tool, and a caller of 64 lines of C. `steps.py` checks them:

* 500 inputs each, cut at random, also into pieces of 0 and 1 bytes: equal to the whole tool and to the real one.
* **Proved for `tr` and `wc`** (`Claim`, `steps/prove.sh`): for all arguments and every way to cut an input below 4 GiB into pieces of at most 64 KiB, the outputs together are what the whole tool's specification says. This is about the Lean functions; the C loop is not proved, and a step that stops is not in it. For `expand` the claim is only tested, on random cases run in Lean.
* What it took: 47 lines for all steps; 236 for `tr`, half of them the old proof with a state added; 204 for `wc`.
* 43 MB of input, equal to the real ones; the whole tools take 1 MiB.
* 30 times a step of `expand` stopped (its output can be 4096 times the piece) and went on with half of it.
* 9 planted mistakes are noticed, for example a state that forgets that we are inside a word.
* 1 MB in seconds, whole and in steps: `wc` 0.022 and 0.037 (one pass more, for "inside a word"), `tr a-z A-Z` 0.20 and 0.20, `expand` 0.016 and 0.013.

**What is not proved:** the C loop; a step that stops and gets half its piece (the claim has no stops); that the machine-code calls, one after another, do what the steps do one after another (each single call is covered by the compiler's theorem); `expand`; when output appears.

## What exists

* **`keys`** is such a step: state and scan codes in, characters and new state out, for any number of codes. `typed` in its specification is a fold, so the law for cuts follows; it is not stated.
* **`fat`** works in rounds, but without a state: it starts again with all sectors read so far. `host_file` is a theorem about the whole loop, the model for ours. Its cost grows with the square of the sectors.
* **`screen`** draws any band of lines, each call with the whole input. **The box** runs a program once, without rounds.

## The 49 tools (by reading them, not tried)

| what must be kept | tools |
|---|---|
| nothing: they read only arguments | 13: `basename cal dirname echo expr false gettext glob ngettext pathchk printf test true` |
| a few numbers, or a size set by the arguments | 21: `asa cat cksum dd expand fold head iconv more nl od rot13 strings tee tr tr1 unexpand upper uudecode uuencode wc` |
| a line, or what the script keeps | 5: `awk cut grep sed uniq` (`sed`: the hold space; `awk`: its variables and arrays) |
| the last N lines | 1: `tail` |
| a line of each of two files | 3: `cmp comm paste`; the step must also say which file it wants next, as `fat` says which sector |
| the whole input | 6: `bytesrev diff join patch sort tsort` |

* **The six cannot.** `sort` can write sorted pieces to files and merge them, but that is another program, with files.
* **"No output after a mistake" does not survive.** Some tools say today: if something is wrong, only a reason comes out (`awk`, `sed2`). In pieces, earlier output is already gone. Their `spec` must then say "the output so far, then the reason", which is also what the real tools do.
* Each tool needs a proof for the step: cheap where a loop has a few numbers, large for `sed` and `awk`. `more` and `awk` must also see where a file ends.

## What `Spec/` would need

**A. The state goes through input and output (recommended).** No line changes: each step is one `Call`, and `CompileCorrect` holds for it, with `inputSmall` for state and piece together. New, outside `Spec/`: the 10 lines above, the layout of the step's input and output (E: 15 lines), and a theorem that chains the calls (E: 200 to 400 lines). If the owner wants the claim for whole streams to be a headline, those 25 lines go into `Spec/`. The caller's loop is C and stays unproved, as the launcher is today.

**B. The state stays in memory.** Then these change: `Call` and `RegisterMapping` (where the state is), `StartCorrect` (the work block contains the state that the last step left), `CompileCorrect` and `CompileRuns` in `Alloc.lean`, both again in `Loader.lean`, the hash in `FROZEN.sha256`; and the compiler's start code with its proofs. It saves only the copying of the state, so it pays for large states: `awk` with big arrays, an editor. It also lifts the limit: under A, state and piece together must fit into 1 MiB.

**C. Only a larger input** helps `sort` and `diff`, which A does not. That is `maxInput` in GROWING_LISTS.md (branch `keep_round1_lists`), with lists that grow.

## An arena

All memory of a step is given back at once: **under A this is already so**, since each call starts with an empty work block. The question is only whether the frees *inside* a step should go.

* Freeing is 5 instructions and a call. A list made, filled with one number, read and freed costs 55 in all, of which the free is about 10 (M for the 55, E for the 10; compiler from before lists grew). In a loop that makes a list each round that is about a tenth; most tools make a few lists for each call, so there is nothing to win.
* **Room is no longer the reason against it.** Now that lists start with 4 numbers, a small list takes 48 bytes, so 100,000 forgotten ones are 5 MB. Before, each took 16 MiB. But a step that makes and drops large lists would still need the sum of all, and not the most at one time.
* What growing lists leave behind, free blocks of the wrong size, is gone at the end of each step anyway.

So an arena inside a step wins a little speed for small lists and trees, and is a danger for large lists. I would keep the frees.

## If the owner says yes

First the theorem that chains the calls, then the other tools with a small state. B when a program needs it.

**Questions:** A first? And may a tool that fails in the middle leave its earlier output, as the real ones do?
