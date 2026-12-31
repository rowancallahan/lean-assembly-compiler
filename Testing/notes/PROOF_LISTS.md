# The proof tool for programs on lists

2026-12-30, on LISTS step 2 (6c5b68f9). Programs that take a list of bytes apart (`b :: t`) or build one (`::`, `++`). Measured with `trialexport/listprogs.py`, a gate step:
programs that nano accepts, and how many of them have a theorem that nano's program is the user's own Lean function:

| programs | accepted | proved | before |
|---|---|---|---|
| lists taken apart (cases.txt) | 53 | 53 | 1 of the first 121 |
| lists built (bcases.txt) | 52 | 43 | |
| ordinary programs (people.py) | 16 | 16 | |
| every list form with every older feature (pairs.py) | 364 | 320 | |
| constant texts and characters (texts.py) | 114 | 110 | 5 |
| a flag or a state in a loop (flagprogs.txt) | 12 | 12 | |

0 wrong. Of the 57 not proved, 53 copy a list that the program itself built (stage 3).
**The release 9782088e does not have this:** there, programs that take lists apart, or use constant texts or characters, are compiled by the proved compiler and tested, but get no theorem per program.

The commits after 9782088e that have no `::` and `++` as results yet: lists taken apart 53 of 53, texts and characters 110 of 114, flags 3 of 3.

**What nano does to a def.** `f : List UInt8 → A → R` becomes `f n x i a`: a count, a list and an index (`LstSpec`). If R is a list and the def builds, there is one more parameter `o`,
the output so far, and `f` writes behind it (`BldSpec`). `%k %l %a %j %e` are nano's own copy loops.

**The lemma, made per def by the tool** (as it does for enums, `Enums.equal`): nano's def, taken as a Lean function, is the user's def on the bytes that `n x i` stand for:

    bytes 0 x i = []     bytes (n+1) x i = (rd x i).toUInt8 :: bytes n x (i+1)
    nano.f n x i a o = o ++ f (bytes n x i) a          (without o: nano.f n x i a = f (bytes n x i) a)
    nano.g x o       = o ++ g (cut x)                  cut x = bytes (len' x) x 0

Induction over `n`, for all other arguments. There are NO side conditions: `bytes` reads as nano reads, also behind the end and with an index that wraps. `len (cut x) = len x` and
`rd (cut x) i = rd x i` hold for every x. Only the last step needs `cut x = x`, for inputs shorter than 2^64, and `StartCorrect` gives that. **The statement of the program's theorem stays as it is.**
A general lemma "proved once" exists (`lists/building/BldThm.lean`, `build`), but the tool would have to find its arguments Z and S for each def; the equation per def needs no search.

Written in `trialexport/ListRules.lean` (the lemmas, 80 lines) and `ProofGen.lean`, namespace `Lists` (150 lines). A list that stays whole is read through `cut` or, if nano hands it on as it is, directly:
the tool tries both.

| stage | what | of the 121 | |
|---|---|---|---|
| 1, done | lists apart and built, helper defs, state, counters, nano's copy loops | 103 | |
| 2, done | together with `Bool`, enums, structures, `Option` (`encU` for the other arguments, as today) | 9 more | |
| texts, done | `puts`, `String`, `'a'`: nano's text number k is the program's text, shown by the kernel for each program | - | |
| 3, waits for LISTS step 3, which changes how such a list is copied | a list that the program built is read or copied (`let y := ..; y ++ y`, an accumulator that is returned): needs "y is shorter than 2^64", which holds because the run did not reach the capacity: the `PEv` form of the Nat mode | 9 more | about 150 lines, the uncertain part |

Each step 3a to 3f of LISTS.md needs its rule here too, or its programs are not proved.
Only `check` (nano reads the user's own text) gets this; `gen` keeps refusing list patterns, since the text is already nano's.

**Tests:** `PROVED` in listprogs.py may never fall; programs with a planted change (a byte, a letter, a character, an order, a side, the first arm) must not be proved. `listattack.py`: 71 pairs of programs with different values, one as Lean's program and the other as nano's text, as if nano had misread it (`else b ++ d`, the rest for the whole, `<` for `≤`, the text's last letter, ..), and names that the tool uses itself: no theorem. The last line of the gate step says how many programs are compiled but NOT PROVED.
