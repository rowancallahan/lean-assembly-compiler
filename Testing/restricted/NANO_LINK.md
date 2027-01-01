# `NanoDoes` from nano's theorem

Build: `lake -f lakefile-link.toml build` (the usual package plus the library `Link`).

## State

`Link.nanoDoes : NanoDoes image` (`Link/NanoDoes.lean`). No `sorry`; axioms: the model's platform
and float functions, `propext`, `Classical.choice`, `Quot.sound`.

`Link/Proved.lean`: `changes_nothing`, `no_panic`, `not_stuck`, `serves_all` are the statements of
`Headline.lean` with the assumption `NanoDoes` gone.

Second checker, 2027-01-01: Doppio (`second/check.sh`, the model's 74 open functions as sample
values) accepts `nanoDoes`, `nanoDoes_not_empty` and the four of `Proved.lean`. For this run
`check.sh` was copied with two changes: `OpenValues.lean` also imports `Link.Proved` and
`Link.Witness`, and `lake` takes `-f lakefile-link.toml`.

The moving clock (`Clock/`), 2027-01-01, the coordinator's run: Doppio accepts `ClockReal.simulates`,
`changes_nothing_real`, `no_panic_real`, `not_stuck_real`, `end_carries`, `serves_real`.

`NanoDoes` asks at most 2 ranges (changed from 128 in 28f7515). With 3 the input (`inbuf`
0x80100000, `440 + 16n` bytes) reaches into `outbuf` (0x801001e0), and nano's `StartCorrect` asks
them apart. Whether the 128 form is true is not shown.

`nanoDoes_not_empty` (`Link/Witness.lean`): the premises are met by a state after a boot.
`not_nanoDoes` (`Link/Refute.lean`): the version before d9d4d8c (no `pmpaddr_n` premise) is false.

## Route

nano's compiler proof (`NanoMain.code_ok`) is run on the kernel's own machine, not on nano's:

| file | what |
|---|---|
| `Machine.lean` | the real state; a step exists only if pc in `decide`, Machine mode, one result for all of `try_step`'s arguments, no register or byte lost |
| `Step`, `Decode`, `Dec`, `Shape`, `Shapes`, `Exec`, `Classes`, `Access` | each of the 390 words of `decide`: nano's step and ours agree (ours has the PMA region from 0) |
| `Target.lean` | nano's target and its laws on that machine |
| `GapA`, `Bytes`, `BytesStep` | the bytes in the image are nano's output for the tree `BoxCert.PC.all` |
| `Cert/`, `Mirror`, `Meaning` | the tree means the Lean `m` |
| `Parses.lean` | the tree is the reference parse of a text (typing facts) |
| `Memory`, `Room` | `decide` needs at most 1000032 bytes of work memory, every input (16 MiB given) |

No statement of nano, `Spec/` or the Sail model is changed. `Joint.nano_theorem` is not used.

## Not covered

* The drivers' contracts (`InitDoes`, `IoDoes`, `PutDoes`) are still assumed.
* The clock in Machine mode: not done, see `CLOCK_PLAN.md`.
