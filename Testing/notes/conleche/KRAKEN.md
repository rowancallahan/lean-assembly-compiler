# x86-64 on Kraken's version for Lean 4.37

**What we use.** `github.com/AeneasVerif/kraken`, the official project, commit `0ed346cb96b11324208bfecc55392edd8e5a25c7` (2026-12-23), not changed.
Before: `120924f904a2c541a446c2cd898a24b44c0181a7` (2026-12-04). The old commit is an ancestor of the new one, 243 commits earlier. The licence is byte for byte the same (MIT). Lean 4.37.0.

**In short.** The rule of every instruction that nano writes is word for word the same. No changed rule makes one of our old proofs false. All our x86-64 proofs hold on the new version, with changes to names and one new small file.

## What changed in the meaning
**1. Reaches nano's instructions, but gives the same values (proved, `Testing/x86/X86K/KLoad.lean`):**
| What | Before | Now | Proof |
|---|---|---|---|
| load, store | a number read from or written to memory | the same through a list of bytes | `load_eq`, `store_eq` |
| parity flag | Kraken's own count of set bits | Lean's own | `cpop_eq` |

**2. New, and nano's decoder produces none of it:**
* Instructions: `div`, `idiv`, `movbe`, `cbw`, `cwd`, `tzcnt`, `lzcnt`, `bsf`, `bsr`, `popcnt`, `bt`, `bts`, `btr`, `btc`, `xchg`, `rorx`, `shlx`, `shrx`, `sarx`, `andn`, `bextr`, `blsi`, `blsmsk`, `blsr`, `bzhi`, `pdep`, `pext`, `jrcxz`, `loop`, `prefetch`, and many vector instructions.
* Outcomes: a divide fault; an atomic change of memory outside the data memory (`xchg`).

**3. Changed, and nano's decoder produces none of it:**
* A vector load or store outside the data memory is now reported as such, before as "not implemented". Our machine stops in both cases.
* `nop` has no length any more; padding is a directive. The constant "address of this instruction" is gone.
* Some vector instructions are now one instruction with a lane width (`paddd` is `padd .W32`); the SHA-256 ones exist for 128 bits only.

**Not changed:** the registers and flags of a state, addresses, conditions, the values that Kraken leaves open (flags after shifts and `imul`), and `Instr.interp`.

**Only moved:** everything stands in the namespace `Kraken.X64`; what x86-64 shares with their ARM model stands in `Kraken/Effects.lean`.

## What changed on our side
* `Testing/x86/Spec/X86/Kraken.lean` (our machine and decoder, still a proposal to you): the commit in the comment, two `open` lines, `Kraken.X64.MachineState` for `MachineState` in 2 places, and one more `_` in a pattern. No rule.
* `KLoad.lean` is new. The other proofs have `open` lines and use `load_eq`, `store_eq`.

## Checked
* All 32 x86-64 modules and the x86-64 main theorem in its new wording (not approved yet): no error, only the three usual axioms.
* Our decoder against `objdump`: 5,600 instructions and 2,520 damaged ones, no difference. The proved copy program runs natively on 6 inputs.
* Errors planted in our machine: `sub` read as `add`, and `shr` as `shl`: the proofs fail. **A load or store outside the data memory that passes instead of stopping: no old proof failed**, because the proofs follow only runs that go well. The machine was right, but nothing checked it. Now `load_outside` and `store_outside` do; both planted errors fail there.
* **The box for foreign code** (`Testing/programs/drivers/prove_kraken.sh`, x86-64 and ARM), which speaks of EVERY instruction of Kraken: proved on the new version, main statements unchanged. **No new instruction leaves the box**, not even the bit tests that reach a word next to the named one, or the atomic exchange. With the write request taken out of the exchange in a copy of Kraken, the proof fails.

## Open
* The whole x86-64 step of the gate (the compiler compiling itself natively, the replay by `leanchecker`): after the merge with `UInt8`. The modules were checked one by one, not with `lake build` in `Main/`.
* **Not verified by us:** that Kraken's rules are those of real processors. We read what changed in the files that we use, not the whole of Kraken.
