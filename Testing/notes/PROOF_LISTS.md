# The proof tool for programs on lists: the plan

2026-12-30, on LISTS step 2 (6c5b68f9). Today nano compiles these programs with its proved compiler, but no theorem says that nano's reading of the text is the user's own Lean function.
Measured with `trialexport/listprogs.py`: **121 accepted programs, 1 proved, 0 wrong**. This is also true for lists taken apart (step 1: 52 of 53), not only for building.

**What nano does to a def.** `f : List UInt8 → A → R` becomes `f n x i a`: a count, a list and an index (`LstSpec`). If R is a list and the def builds, there is one more parameter `o`,
the output so far, and `f` writes behind it (`BldSpec`). `%k %l %a %j %e` are nano's own copy loops.

**The lemma, made per def by the tool** (as it does for enums, `Enums.equal`): nano's def, taken as a Lean function, is the user's def on the bytes that `n x i` stand for:

    bytes 0 x i = []     bytes (n+1) x i = (rd x i).toUInt8 :: bytes n x (i+1)
    nano.f n x i a o = o ++ f (bytes n x i) a          (without o: nano.f n x i a = f (bytes n x i) a)
    nano.g x o       = o ++ g (cut x)                  cut x = bytes (len' x) x 0

Induction over `n`, for all other arguments. There are NO side conditions: `bytes` reads as nano reads, also behind the end and with an index that wraps. `len (cut x) = len x` and
`rd (cut x) i = rd x i` hold for every x. Only the last step needs `cut x = x`, for inputs shorter than 2^64, and `StartCorrect` gives that. **The statement of the program's theorem stays as it is.**
A general lemma "proved once" exists (`lists/building/BldThm.lean`, `build`), but the tool would have to find its arguments Z and S for each def; the equation per def needs no search.

**Tried** (`trialexport/lists_proto.lean`, 100 lines, by hand, 3 standard axioms): the step equations of 8 loops (upper case, reverse with `++ [b]`, first line, run lengths with state, sum, max, an `if`
in the middle of a `++`, decimal digits) and a def that hands its input on: one `simp only` line with the same 10 rules proves all. The induction itself and the tool's part are not tried.

| stage | what | of the 121 | lines (estimate) |
|---|---|---|---|
| 1 | `bytes`, `cut` and their rules; find `n x i` and `o` in nano's def by comparing the two types; make and prove the lemma; nano's copy loops; the last step | up to 98 | 250 Lean |
| 2 | together with `Bool`, enums, structures, `Option` (`encU` for the other arguments, as today) | 10 more | 60 |
| 3 | a list that the program built is read or copied (`let y := ..; y ++ y`, an accumulator that is returned): needs "y is shorter than 2^64", which holds because the run did not reach the capacity: the `PEv` form of the Nat mode | 13 more | 150, the uncertain part |

Of the 60 ordinary programs nano takes 16: stage 1 covers 15, stage 2 the last one (`Bool` as a result). Each step 3a to 3f of LISTS.md then needs its rule here too, or its programs are not proved.
Only `check` (nano reads the user's own text) gets this; `gen` keeps refusing list patterns, since the text is already nano's.

**Tests:** `PROVED` in listprogs.py goes up with each stage and may never fall; the same programs with one token changed on the Lean side must not be proved; planted mistakes in `bytes` (index + 2) and in
the place of `o` (`f .. ++ o`) must make every proof fail.
**Until then** the gate says it: step "lists taken apart or built", last line "N programs .. compiled, NOT PROVED".
