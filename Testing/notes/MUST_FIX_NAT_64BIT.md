# MUST FIX: `Nat` and `Int` stop at 64 bits, Lean's do not

**Status: OPEN. Temporary by the owner's decision (2026-12-26). This must be done before nano is called finished.**
Do not close, archive or shorten this note until nano's `Nat` and `Int` give Lean's result at every size.

## What is wrong
Lean's `Nat` and `Int` have no upper limit: Lean switches to big numbers by itself. nano will keep them in one
64-bit word. A program whose exact result does not fit gets an answer in Lean and no answer in nano.

## What is allowed until then
nano may **reject** the program at compile time, or **stop** at run time. It may never give a wrong answer.
1. Every `Nat`/`Int` operation that can leave the 64-bit range is checked. No silent wrap-around, in any operation.
2. When a check fails, the run ends with a stop of its own (`Stop.big`, status **-4**) and no output is reported. (Owner, 2026-12-31: wording C of NAT_HEADLINE.md. Before: the stop of a full list, -2; that one can no longer happen
   with enough work memory, and the theorems that say so would have become false.)
3. `Sem` takes the same stop at the same place. `nano_outcome_*` has it as a further outcome; `nano_theorem_*` assumes `UsesNat src = true → NoBig src input`, which is true by computing for a program without `Nat` operations.
   For each operation it is proved that the stop comes exactly when the exact result is 2^64 or more.
4. `Nat` subtraction gives 0 below zero, `x / 0 = 0` and `x % 0 = x`, as in Lean. These are results, not stops.
   For `Int`, check Lean's rounding of `/` and `%` first; do not assume it is what the CPU does.

5. (Owner, 2026-12-28) The stop may also come when only a value on the way is too big: `(a * b) % 10` may stop although its result is one digit.

## What the theorem must say
At c96eac2c `Joint.nano_theorem` assumes `NoCap src input`. For a run that hits the limit it says **nothing**: not that
the run stops, not that the output is absent (Testing/TRUST.md, "Not claimed"). Nano/Run/CapRun.lean, CapNode.lean and
CapStart.lean contain lemmas that such a run reaches the status -2 exit, but no headline states it.

**2026-12-31: replaced by rules 2 and 3 above** (own stop, -4, wording C). What stood here before:

**Required before `Nat` or `Int` is merged:** a companion theorem next to the headline, for each target: compiled,
started correctly, enough work memory, and NOT `NoCap` => the machine returns with status -2, reports no output, and leaves
the caller's memory alone as in the normal case. Together with the headline: the right answer, or a visible stop.
The headline statement itself does not change.

## The trial's stop (2026-12-30, Testing/nattrial): works by accident of the list size, needs one of its own
nano has no way to stop on purpose, so the trial's helper stops by filling a list. Since lists grow (GROWING_LISTS.md) a list is full only at 2^28 numbers, more than any
machine here has memory for. So the stop now comes when the work memory is full: status -1, not -2, the same as a real lack of memory; and it takes 0.27 billion
instructions with 256 MB of work memory, about 1 billion with 1 GB (before: 59 million). Never a wrong value. **Open:** a primitive that stops at once with a status of its own.

## Doing it properly
Big numbers as Lean has them: one word while small, heap digits when large, with proofs that each operation equals
Lean's. This needs heap objects of varying size, so it comes after the memory design (MEMORY_DESIGN.md).

## Closed when
- Tests at and around 2^63, 2^64, 2^128 and a factorial program match Lean on all targets, with no stop.
- No `Nat`/`Int` operation can cause `Stop.big` (running out of work memory is a separate, documented limit).
- The entries in ROADMAP.md, FEATURE_BLOCKERS.md and TRUST.md that point here are removed in the same commit.
