# What the machine theorems say when a number reaches 2^64
**Decided by the owner, 2026-12-31: C, with status -75.** With the coordinator's addition: the further line of `nano_outcome_*` says `UsesNat src = true` too, so it falls away by computing for a program without `Nat`.
**Open:** `Joint.nano_theorem` and the other general theorems with `NoCap` conclude an output from `NoCap` alone; with `.big` in `Sem` that is false. They need the same line as `nano_theorem_*` (advice), or a wider `NoCap` (not advised: the text would look unchanged).
Fixed already: such a run may stop, it never gives a wrong answer (MUST_FIX_NAT_64BIT.md, stays open).

**Why the old plan is out.** Rules 2 and 3 of that note let a number that is too large take the stop "a list is full" (status -2). The theorems that are about to be merged (branch of MEMORY-SHARE) say
that this stop cannot happen when there is enough work memory. With numbers that take it, they would be false. So `Nat` gets **a stop of its own**: `.big` in `Sem`, with status **-75**
(-1 is too little memory, -2 was a full list, -3 is an output longer than its block).

`NoBig src input` below: `Sem`, the program's meaning, does not end with `.big` on this input. It can be run, so it can be tested for one input; for all inputs it needs a proof about every value on the way.
`UsesNat src`: a checked operation stands in the source; computed from the text.

| | A: a condition, as before | B: a further outcome | C: B as the main theorem, and A only for programs with `Nat` |
|---|---|---|---|
| `nano_theorem_*` | `.. ∧ (NoBig src input) → ∃ out ..` | `.. → (∃ out ..) ∨ ((¬ NoBig src input) ∧ (∃ f, StopsWith -75 .. f))` | `.. ∧ (UsesNat src = true → NoBig src input) → ∃ out ..` |
| `nano_outcome_*` | unchanged; true only with the condition | the same further line | the same further line as B |
| a program without `Nat` | must first show `NoBig` (a lemma does it): **the text gets weaker** | must first remove the further outcome (the same lemma) | **as today**: the condition is true by computing `UsesNat src = false` |
| a number too large | the theorem says nothing | the run returns, status -75, no output, nothing else in memory changed | as B, in `nano_outcome_*` |
| a user with `Nat` must prove | `NoBig` for their inputs | nothing; they get "right or a visible stop" | nothing for `nano_outcome_*`; `NoBig` for the sure answer |

**Recommendation: C.** `nano_outcome_*` is then the statement to quote for a program with `Nat`: too little memory and -1, or a number too large and -75, or the output that Lean's `main` has.
`nano_theorem_*` stays the statement for "it answers", and nothing gets weaker for a program without `Nat`. MEMORY-SHARE also prefers the further outcome as the main form: the proof tool's
`RightOrStops` has this form already.

**What must be proved with it, whichever is chosen**
1. No checked operation in the text → `Sem` never ends with `.big` (by looking at which rules can give it).
2. `Sem` ends with `.big` → the machine returns with -75, for each target. The proof for -2 (`host_stop`, `run_cap`) is the pattern.
3. **When the stop comes:** for each operation, `.big` exactly if the exact result is 2^64 or more. Without this, "`¬ NoBig`" could hide a compiler that always stops. It is one line per operation in `Sem`, and
   belongs into the text the owner reads.
4. A value on the way counts: `(a * b) % 10` may stop (owner, 2026-12-28).

**Not claimed by any of the three:** which inputs stop, in words of the user's Lean program. `NoBig` speaks of the values in nano's own evaluation. That is as good as Lean's because every operation gives
Lean's value or the stop (point 3), but the reader has to accept `Sem` as the place where "on the way" is defined.

**The question to the owner:** A, B or C; and is -75 all right?
