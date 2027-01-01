# One step of our code with the clocks apart

Two states agree on `E` (`Agree`, Step.lean): same memory, same registers outside `E`.
`E` is inside `mtime`, `mcycle`, `mip`, `mtimecmp`, `x6` (t1, which box.S uses for the clock).

- `word_step` (Words.lean): a word of `table` (the 253 words of our Machine-mode code outside
  `decide`), from two states that agree on `E`, steps both to states that agree on `E'`.
- `decide_step`: the same for the words of `decide` (`Link.decWords`).
- `step_minstret` (Kinds2.lean): `csrw minstret`.
- `table_is_image`: the kernel checks that the table holds every word of the image outside `decide`
  and the drivers. `table_forms`, `decide_forms`: every word has a form in `Ready` (or is `minstret`).
- `first_word_met`, `t1_stays_refused` (Witness.lean): a premise that is met; a wrong version refused.
- Table.lean is made by `gen_table.py`.

Build: `lake -f lakefile-link.toml build Clock.Witness`.

NOT proved here:
- that `Ready` holds (accesses in range, CSRs present, targets aligned, which registers are read)
  at each reachable state. `Ready` asks for the state `u` only; `Agree` carries it to the other.
- that every reachable Machine-mode state has its pc at one of these words.
Both belong in the Safety proof. The two form checks are on the instruction's shape only.
The drivers are one contract step each and are not covered.
