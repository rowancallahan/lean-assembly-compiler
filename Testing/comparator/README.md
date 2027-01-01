# Checking a proof with something other than the Lean that built it

| when | what | time |
|---|---|---|
| often, as a first try | `quick.sh DIR MODULE THEOREM...`: Doppio | the export, plus seconds (`Joint.nano_theorem`: 50 s together) |
| before a release | `release_check.sh CHECKOUT OLD`: the wording of OLD, and all checkers | about 45 min with the build |

**Doppio** (github.com/leanprover/doppio, Apache-2.0) is a proof checker in x86-64 assembly with a Lean proof about its own bytes: if it ends with status 0, con-leche accepts the file, too. That proof stands on Kraken, as nano's x86-64 side does. It is their proof; we have not rebuilt it. Get it with `git clone --depth 1 https://github.com/leanprover/doppio`, then `DOPPIO=.../checker/bin/doppio`; `quick.sh` compares the SHA-256 with the one that the theorem names.

What a yes does not say:
- that the statement is the one you want: read it, or `release_check.sh`;
- anything about what is only tested (nano reads a text as Lean does).

What it cannot do: proofs with other axioms than `propext`, `Classical.choice`, `Quot.sound` are declined (status 2). So everything on the Sail RISC-V model, whose open functions are axioms: `JointCloseRV`, the LeanBox's `Safety`. For these: `#print axioms` and leanchecker. It saves checking time, not building time.

Measured 2027-01-01, the eight headline theorems (an export of 802 MB, 2 min): Doppio 4.7 s on one core. A damaged proof: status 1.
