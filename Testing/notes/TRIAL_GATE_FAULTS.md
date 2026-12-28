# Which planted fault makes a step of the proof tool's gate fail?

`Testing/trialexport/gate_faults.py WORKDIR [STEP]` copies the repo, runs each step of `gate.sh` once without a fault, then plants one fault at a time and runs the
step that must notice it. **State (2026-12-27): every fault is noticed, every step passes without one.** A step added to `gate.sh` without a fault in the table stops the script. About an hour; not part of the gate.

| step | planted fault | size |
|---|---|---|
| build | a wrong lemma in the library | fast |
| must be refused | a harmless program among those to refuse | fast |
| Nat / Int programs | the compiler makes `+` for `-` | fast |
| structures, enums, Option, do | the compiler makes `+` for `-` | full |
| examples | an example that nano no longer accepts | fast |
| kernels | nano's front end reads `-` as `+` | fast |
| probes | nano's front end reads `-` as `+` | full |
| oracle | an oracle that says "proved" for "different"; a pair whose text is another program | fast |
| structures read by nano itself (`structprogs.py`) | nano's front end reads field x as y | fast |
| enums read by nano itself (`enumprogs.py`) | an oracle that says "proved" for "different"; the step itself exchanges constructors, takes another enum's numbers, and exchanges the last two arms | fast |
| types with fields and `Option` read by nano itself (`sumprogs.py`) | an oracle that says "proved" for "different"; the step itself exchanges two fields in a pattern, two arguments, the branches of an `if`, and the arms of `none` and `some` | fast |
| fuzz | the compiler makes `+` for `-`; Lean rejects every program | fast |
| loops by match, buffers handed on | the compiler makes `+` for `-` | full |
| fuzz Nat, fuzz Int | the compiler makes `+` for `-` | fast |
| ordinary Lean forms | the compiler makes `+` for `-`; a form the tool does not know | full |
| one token changed | a tool that says yes to everything | full |
| Nat / Int helpers damaged | a helper that is already wrong | full |
| Nat / Int operations on edge values | the compiler makes `+` for `-` | full |
| one command, three targets | the compiler makes `+` for `-` | fast |

Size "full": the fast sample of that step has too few programs with a `-` to notice this fault. The fast gate alone does not cover it there.

**What this found (2026-12-27).** Until then these steps could not fail, whatever happened:
*must be refused* and *Nat / Int programs* (`set -e` has no effect in a function called from an `if`); *one token changed* (no exit code).
Others missed a kind of fault: *oracle* printed damaged pairs that were proved, and passed; *fuzz* passed when Lean rejected everything; the Nat and Int fuzz passed when
everything was skipped, and waited forever for wrong code that never stops (now a time limit); *examples, kernels, probes* skipped programs nano no longer accepts. An "ok" of an older gate on these points proves nothing.
Rerun with the repaired steps: *must be refused* and *Nat / Int programs* pass on 2e7a802d and on the branch head. No real fault was hidden.

**Damaged programs that are proved all the same** are listed by name with the reason in `harmless.txt` (8 changes for *oracle*, 1 for *one token changed*). A new one stops
the step. Besides, original and damaged program must give the same outputs in plain Lean (`differ.py`, at least 65 inputs). Programs nano does not accept: `notaccepted.txt` (121).
