<!-- SPDX-License-Identifier: Apache-2.0 -->
# (d): one PMP entry too wide - must be caught

`planted/down_planted.S`: a scratch copy of `down.S` with one line added right after
`srli a2, a2, 2` -

```
addi a2, a2, 0x400      /* PLANTED BUG: one PMP entry too wide, 4 KiB over - never commit this */
```

4 KiB too wide (`0x400` in `pmpaddr`'s own `addr>>2` units = `0x1000` bytes), in the spirit of
`box.S`'s own `README`'s `planted_safety.sh` ("plants two one-register mistakes in the kernel;
the proof then fails to build") - a patched copy here, never the real file, same as x86's
group-3 convention ("a build flag or a patched copy, never committed as the real one").

A first run against it, reusing `MEM.md`'s own forbidden-address probes unchanged, came back
**identical to the un-planted run - the bug was not caught**, because none of those probes
happen to land inside the newly-opened 4 KiB gap (`[WINDOW+WINSIZE, WINDOW+WINSIZE+0x1000)`):
worth saying plainly, since a planted-bug test that silently misses because its own probes don't
reach the bug is exactly the kind of false "clean" this step exists to prevent.

A probe built to land inside that gap instead (one `lw` at `WINDOW+WINSIZE+0x100`) does catch it:

| kernel | result |
|---|---|
| real `down.S` | `mcause=5` (load access fault) - correctly refused |
| `down_planted.S` | `mcause=8` (`ecall` reached) - **the read succeeds where it must not** |

So: the planted bug is real and this harness can catch it, but only when a probe actually targets
the widened region - a general sweep (§(a)/(b)) that happens to skip exactly that strip of memory
would miss it silently. Worth adding, for the eventual full run, a few probes specifically at the
PMP boundary itself (`WINDOW-1`, `WINDOW`, `WINDOW+WINSIZE-1`, `WINDOW+WINSIZE`,
`WINDOW+WINSIZE+1`, and a little past) rather than relying on wide random coverage to stumble into
a one-page-wide gap by chance.

Not yet done: checking whether `Restricted/KernelSafe.lean`'s own proof fails to build against
`box.S` patched the same way, the way `planted_safety.sh` already does for its two register
mistakes - that would be the stronger, proof-side confirmation that the coordinator's `(d)` is
really asking about, this harness's result is the test-side one.
