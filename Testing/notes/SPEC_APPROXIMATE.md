# Places in the spec that may be rough for now

The owner, 2027-01-01: they will write the specification anew later and join it to this one with an adapter, so "spec can be approximate for some parts, not the main 'compiler is correct' part".

**Stays exact, and comes to the owner before it changes:** `nano_theorem` and its three machine versions, what they stand on (`CompileCorrect`, `StartCorrect`, `Finishes`, `NoCap`, `memoryNeeded`, `MainIs`, `Consts`, `PreludeOk`), how a run may end, and the rules that say what a text means: a rule may refuse too much, never read a text otherwise than Lean.

**May be rough, but the owner is still asked before any change:** ("ask me before changing spec though", the same day). Wording, names, doubles and helper statements outside of that need not be perfect, because the new spec replaces them. Nothing in `Spec/` changes without the owner's yes to the old and the new text. Each rough place is written down here, with what the new spec should say instead. Rough never means false: no promise that is not proved, and nothing weaker under the same name.

| place | what is rough | for the new spec |
|---|---|---|
| `Spec/Alloc.lean`, `CompileServes` | says "64 KiB and 64 bytes for each input byte are enough" only for inputs up to 2^20, a number written out | a bound for every length, or none |
| `Spec/Alloc.lean`, source text | the compiler takes at most 1 MiB of text | goes with the push on program size |
| order of bytes in types (`MUST_FIX_TYPE_ENCODING.md`) | an encoding for now | the owner decides |
| `Spec/Implements1.lean`, `Code`, `ArrCode`, `Encode`, `Ty`, `Tree` | not needed by the main theorem | may be left out (SPEC_IN_ENGLISH.md) |
| `Spec/ARM/README.md` | out of date | write anew |
| `Main/Side/NatWitness.lean` (`noBig_iff`, `answers`, `stops`; on nat4) | an example for one named program: its numbers stay below 2^64 on exactly the inputs of at most 64 bytes | may be left out, or a program of the owner's choice |

**Two remarks for the new spec** (exact places, nothing to change now): `UsesNat` is a convenience: a program without `+` or `*` on `Nat` satisfies `NoBig` by itself, so `NoBig src input` alone is enough. And `NoBig`, `UsesNat` and the status -75 go away with larger numbers (BIG_NAT.md).
