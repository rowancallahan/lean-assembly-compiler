# `NanoDoes` from nano's theorem

Build: `lake -f lakefile-link.toml build` (the usual package plus the library `Link`).

## State

`Link.nanoDoes : NanoDoesTwo image` (`Link/NanoDoes.lean`). No `sorry`; axioms: the model's
platform functions, `propext`, `Classical.choice`, `Quot.sound`.

`NanoDoesTwo` (`Link/Statement.lean`) is `NanoDoes` (`Restricted/Kernel.lean`) with one premise
changed: `u.read.length + u.write.length ≤ 2` instead of `≤ 128`.

* With 3 or more ranges the input (`inbuf` 0x80100000, `8*(55+2n)` bytes) reaches into `outbuf`
  (0x801001e0). nano's `StartCorrect` asks them apart, so `≤ 128` cannot come from nano's theorem.
  Not shown whether `≤ 128` is true or false.
* The kernel has 2 ranges (`Fits.count`). Until `Kernel.lean` takes `≤ 2`, `Safety` and
  `one_round` still assume the unproved `≤ 128` form.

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
* The clock in Machine mode: separate piece, not started.
