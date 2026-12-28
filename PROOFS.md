<!-- SPDX-License-Identifier: GPL-2.0-only -->
# How hard are the proofs? Measured on this slice

Lines without comments and blanks. "Statement" is definitions and theorem statements, "proof" the rest. "l4v" is the proof text of
the lemmas with the same role, without the libraries they use. Time: wall clock of the AI session that wrote it, all failed attempts
included; it is not a measure for people.

| | abstract spec | statement | proof | minutes | l4v lemma | l4v proof |
|---|--:|--:|--:|--:|---|--:|
| capability lookup = abstract lookup | 34 | 78 | 165 | 2.4 | `rab_corres'`, `lookupSlotForThread_corres`, `getSlotCap_corres`, `getSlotCap_tcb_corres` | 184 |
| waiting iff in the queue: send, receive | | 151 | 399 | 3.8 | `si_invs'`, `ri_invs'` (for all invariants at once) | 212 |
| linked ready queue: enqueue = list | in the next row | 128 | 265 | 3.3 | `tcbSchedEnqueue_corres` | 179 |
| `sendIPC` = `send_ipc` | 115 | 39 | 244 | 1.5 | `sendIPC_corres` and 12 lemmas it needs | 462 |
| sum, with shared parts (`Abstract/Structures` 76, `Proofs/Monad` 25) | 225 | 413 | 1,081 | 11 | | 1,037 |

Not in the table, for it has no l4v counterpart: `Proofs/LookupBytes.lean`, the port's lookup = the byte program that nano compiles: 146 lines
in all, about a minute.

The table flatters Lean: **each statement here is weaker than its l4v counterpart.** The invariant is one of dozens. `send_ipc_corres`
leaves out fault messages, capability transfer, the reply capability and the abstract derivation tree. The state relation leaves out bitmaps,
capabilities and notifications. On the other hand these numbers contain the small library (`wp`, frames, heap), which l4v has elsewhere.

That lookup ends is checked by Lean at the definition: abstract 4 lines of proof, port none. l4v: about 20 lines.

## What was painful

* **Linked objects.** Putting a thread at the head of a queue writes three objects. The proof needs that queues have no thread twice, that two
  queues share no thread, and that a thread outside the queues has no links: 265 lines, state relation included, for the easiest operation on a
  doubly linked list. Removing from the middle is not done here (l4v: `tcbSchedDequeue_corres`, 208 lines).
* **Aliasing** cost about 150 lines, once: one map with typed objects, and a lemma for each type about what a write leaves alone.
  A TCB contains capability slots, so a write to a slot is a write to a TCB.
* **Monads.** Unfolding `do` blocks gives large terms; the proofs rewrite one step at a time. A `match` in the middle of a `do` block
  becomes a local function that is awkward to reason about, so one function of the port was split (`activeBoundNotification`).
  In the first text of the abstract `reschedule_required`, `| _ => return ()` left the whole function, which Isabelle's
  `return` does not do. **The proof found this mistake.**
* **Missing automation.** "This function changes no thread state" is one tactic of 15 lines (`frame`) and works everywhere: l4v's
  `crunch`. For refinement there is nothing: each step names both states by hand. A tactic like l4v's `corres` would be the first thing to build.
* Not painful: words and bits (`omega`, a few lemmas about shift and mask), termination, case distinctions.

## Do the assumptions hold where the kernel runs?

The theorems assume the invariants before the call. `simtest check` computes both (waiting iff queued; ready queues, links, bitmaps) after
every kernel entry of the two test systems, and checks that a damaged state is noticed. That is a test.

## Estimate for the whole (an estimate, not a result)

Counted: l4v's invariants for RISC-V 59,600 lines (42,700 shared, 16,900 RISC-V), Haskell = specification 77,000 (62,400 + 14,600).
Together 136,600. The proof that the C code matches is not counted; with the port as the program it is replaced by trust in, or a proof of, a compiler.

* **Size: 95,000 to 270,000 lines of Lean** for the same statements (0.7 to 2 times l4v). On this slice the ratio is about 1 with weaker
  statements; better automation pulls down, the missing strength pulls up. Added to that: the rest of the port (the Haskell has 6,200 lines, this slice is
  1,250 lines of Lean) and of the abstract specification (6,200 lines of Isabelle; 225 lines here).
* **Time: 60 to 650 hours of sessions like this one.** At this slice's speed (about 140 lines a minute) it would be 11 to 32 hours.
  The slice is the easy part, so this is multiplied by 5 to 20. That factor is a judgement and was not measured.
* Assumptions: same design as l4v (invariants, abstract specification, refinement); no MCS, SMP, hypervisor; the port may keep
  functional maps for memory. If the state must be bytes that change in place, a further refinement comes on top, not estimated here.
* Where l4v's volume is, and nothing here tells how it would go: capability derivation and revocation (`CNodeInv_R` 8,000 lines, `CSpace_R` and
  `CSpace1_R` 10,900), creating and destroying objects (`Untyped_R`, `Retype_R`, `Detype_R` 12,400), virtual memory (RISC-V directories).
  Invariants there depend on each other, and a new one reopens old proofs. **This slice contains none of that**, so the upper end is more likely than the lower.

What to try first if this goes on: `cteInsert` and `emptySlot` with the derivation list, because it is the smallest piece of the hardest part.
