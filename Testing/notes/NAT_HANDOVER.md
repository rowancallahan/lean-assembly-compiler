# NAT_HANDOVER: `+ - * / %` on `Nat`, what is built and what is left (2027-01-02)

Branch `keep_round1_nat4`. Base: release 5afd23403 merged in 1f1d996fc. Lean 4.37.0. The compiler: `B2.bin` 722,044 bytes, a fixed point.
**No full gate has run on this version.** What changed for the user and the owner's approval: NAT_OWNER_PAGE.md. Statements before and after: NAT_STATEMENTS.md.

## Built
<!-- built: filled in again when the last build ends -->
| what | state at 21:15Z |
|---|---|
| compiler's own certificates and source link (`CExpr`, `Num`, `Top`) | built |
| RISC-V: JointCloseRV, JointAcceptRV | built |
| RISC-V beside it: `Nano.Expr.CLean` | **not built** (killed for lack of memory), runs alone after ARM |
| SelfInQuiet, SelfInPath | built, after their numbers were made anew |
| x86-64: JointCloseX86, JointAcceptX86 | built |
| ARM: JointCloseDM, JointAcceptDM | **building** |

Passed on this version: type_place, type_place_struct, stages, texts, why, generated, spec, selfhost, terms (before its last two extensions; the new part alone passes), test_registry.
**Never run to the end on it:** every other step, above all regress, numrule, leanc, structnative, enumnative, optionnative, crossnative, deadarm, byhand, own, and every replay by leanchecker.

## Left, in this order
Needs `../deps/sail-riscv-lean-435`, `../deps/kraken`, `../deps/code-verification` beside the checkout, 15 GB of memory, **nothing beside a proof build** (`Nano.Expr.CLean` was killed that way once).

**1. Axioms and statements.** The step prints both; the statements are FAIL until step 2, and that is right: they did change. Look only at the axioms here.
```
L86="lake -f lakefile-x86.toml --packages=lake-packages-x86.json"; LDM="lake -f lakefile-arm.toml --packages=lake-packages-arm.json"
eval "$(grep -E '^(FINALS|STOPS)=' Testing/scripts/main_checks.sh)"; ALL="nano_theorem nano_theorem_compiled $STOPS"
JM=JointLean,JointChecked,JointWitness,CleanStop,JointAccept,Side.NatWitness
ax() { { echo "import $1"; shift; for t; do echo "#print axioms $t"; done; } > /tmp/Ax.lean; $L env lean /tmp/Ax.lean | tr -d '\n' | grep -o "axioms: \[[^]]*\]" | sort | uniq -c | cut -c1-200; }
(cd Main && L=lake   && lake build ${JM//,/ } JointTypes AcceptPin && ax "${JM//,/
import }" $FINALS)                                                              # one line: [propext, Classical.choice, Quot.sound]
(cd Main && L=$L86   && ax JointAcceptX86 $(printf 'JointCloseX86.%s_x86 ' $ALL))      # the same one line
(cd Main && L=$LDM   && ax JointAcceptDM $(printf 'JointCloseDM.%s_dm ' $ALL))         # the same one line
L=lake; ax JointAcceptRV $(printf 'JointCloseRV.%s_rv ' $ALL)                          # one line: the 3 and the 74 of the Sail model (review_axioms.txt)
```
**2. Pins.** The owner's yes to the new statements was passed on by the coordinator (NAT_OWNER_PAGE.md). First without `--pin`: it shows each difference; compare with NAT_STATEMENTS.md. Anything that is not there: stop and ask. Then
```
P=--pin   # then once more with P=--pin-defs, then with P= : every line must say "as pinned"
H=Testing/scripts/headline_pin.sh
(cd Main && ../$H $P lake $JM $FINALS)
(cd Main && ../$H $P "$L86" JointAcceptX86 $(printf 'JointCloseX86.%s_x86 ' $ALL))
(cd Main && ../$H $P "$LDM" JointAcceptDM $(printf 'JointCloseDM.%s_dm ' $ALL))
$H $P lake JointAcceptRV $(printf 'JointCloseRV.%s_rv ' $ALL)
git add -A Testing/scripts && git commit
```
**3. The gate.** All steps, from a clean checkout of the commit of step 2:
```
ROOT=1 ROOT_JOBS=2 ARM=1 X86=1 PROOFGEN=1 KERNELS=1 FEAT=1 bash Testing/scripts/main_checks.sh /tmp/gate > /tmp/gate.out 2>&1
```
A part: `GATE_STEPS="selfhost regress numrule" bash Testing/scripts/main_checks.sh DIR` (selfhost builds what fuzz_lean, fuzz_j, own, fuzz_feat, regress use). Every SKIP that `ALLOW_SKIP` does not name is a FAIL: name there only what the machine cannot do.

If the release has moved on: merge it first. A change under Spec/, Nano/, Main/ or bridge/ that the compiler's text depends on means building the processors again (about 3 h with 2 jobs).

## Known, and open
* `UInt8`: no proof per program, the proof tool has no rule (`uint8.patch`, unfinished). `terms` prints it, and fails when the gap is closed. The coordinator gives it to another session, for any width.
* `p.r + 1` with a `Nat` field `r` is refused (`1 + p.r` works): repaired with the loops (`TypSpec.oper`, `s0.c = 1`).
* MUST_FIX_NAT_64BIT.md stays open: a run stops with -75 at 2^64. The plan for larger numbers is BIG_NAT.md; whether they grow as in Lean or have 128 bits first is a question to the owner, not answered.
* op_probe.py here demands the three shift forms that the one on keep_round1_extras lets be refused. At a merge keep this one.

## Loops (FOR_TODAY.md)
Nothing of them is in the compiler. Done:
* `Testing/nano/loops/DoTrial.lean`: rules, text to text, in the shape that nano takes today. Wrong against Lean: 0. nano's term proved by the proof tool: 2,003 of 2,003 (`small`, every 4th), 334 of 334 (`rand`).
* `LoopsEq.lean`, tactic `loops_eq`: the text with `for` equals the rewritten one, for all inputs: 1,021 of 1,021. No rule yet for `for x in array`.
* The proof tool takes `+ - * / %` on `Nat`, so `i + 1` is no obstacle.

Next: the full sets once, **before** the stage is built (hours, nothing else beside it):
```
cd Testing/nano/loops; lean -c /tmp/dt.c DoTrial.lean && leanc -O1 -o /tmp/trial /tmp/dt.c; (cd ../../trialexport && lake build Oracle)
export PGLIB=$(cd ../../trialexport && pwd)/.lake/build/lib/lean LEAN_BACKTRACE=0 J=2 NANO=1 PROVE=1 GAPS=0
for p in trap small rand; do W=/tmp/loops_$p python3 loops.py /tmp/trial $p; done     # a sample: a number behind it, `small 40`
```
Every program the rules take must be `proved` on both lines. Then the stage, in the order of FOR_TODAY.md; that pair of proofs is its condition.
