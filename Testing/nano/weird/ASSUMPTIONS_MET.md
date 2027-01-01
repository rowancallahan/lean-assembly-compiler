<!-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -->
# Round nine: every assumption, in one table

For each headline "for all states/inputs satisfying these premises, there is a run/result
meeting the spec" claim in five areas: every hypothesis, and how it stands. Four ways, per the
coordinator's correction to a SANDBOX example this round: **proved**; **witness** (some machine
meets the premises at all — weak by itself); **holds for our image** (tested or proved, about the
real compiled system, not a stand-in machine); or **true only with a reading that stands in a
comment elsewhere**, not in the statement's own words — not a false assumption, a gap in what the
statement *says*. "Neither" means none of the four. Nothing here is reported as false without a
Lean proof or the exact line of the model that reads it; where an apparently-missing premise
turned out to already be covered by unfolding a definition, that is recorded too, not silently
dropped.

## Two findings to report at once

**1. CORRECTED by the coordinator: not a gap, history.** First reported as "`armSail` has no
compiler-correctness theorem at all." Wrong: it had one, `ArmSail.C_correct_armSail`
(`Arm/sail/ArmSail/Top.lean`), until the owner froze the whole Sail-ARM side off the main line
(`168bdbb74`, "F2 (owner-approved)", tag `sail-arm-frozen`) — `Arm/sail` and the rest of that
tree were removed, and `Spec/ARM/Sail.lean` itself "stays in Spec/, unchanged and not built
(owner)" by that commit's own words. The real, still-live problem: `Spec/ARM/README.md` was not
updated by the freeze and still describes `ArmSail.C_correct_armSail`/`Arm/sail/ArmSail/Top.lean`
in its "Role" and "Checked" sections as if the proof is still there. Classification: the frozen
claim about `armSail` itself is **true only with a reading that stands in a comment elsewhere**
(the freeze commit's own message, not anything in `Spec/ARM/Sail.lean` or the README) — the
README's description is simply **stale**, a documentation bug, not a proof gap. Lesson: check
`git log` for a directory before reporting that a theorem for it was never attempted.

**2. CORRECTED by the coordinator: true, but said too much.** First reported as "no theorem at all
connects the 49 tools' Lean proofs to the compiled binary." That is too strong — `nano_theorem`
(proved once, for every compiled program) already *is* the text-to-machine-code step; "the code
does what some Lean function says" is not missing for any of the 49. What is genuinely missing is
narrower: **`FrontEndOk`** — that nano's own parse of a tool's *source text* gives exactly the
Lean function `<tool>_correct` is stated about, per tool. Today that link is tested but not proved
for most of the 49; `Testing/trialexport` (`keep_round1_rflcheck`) now proves it per program for a
growing subset (count to be added, from SONNET-RFL). `tools/build.sh`'s "UNPROVEN GLUE" comment is
a real, separate concern — the scripts around the compiler, not the compiler's own correctness —
and should not be conflated with `FrontEndOk`. Classification: **neither**, but only for
`FrontEndOk` specifically, and only for the tools `trialexport` has not yet reached.

## Area 1: nano on three processors

| Theorem / hypothesis | Proved | Witness | Holds for our image | Note |
|---|---|---|---|---|
| RISC-V `C_correctLO` (full statement) | Yes, `Main/RvTop.lean`, no `sorry` | — | Yes | modulo ~70 extra axioms (IEEE-754 float primitives, LR/SC reservation protocol) — self-disclosed in `JointCloseRV.lean`'s own comment and tracked by `Testing/scripts/review_axioms.txt`; not hidden, but x86/ARM-DeepMind carry no matching disclosure of an equivalent axiom count, an asymmetry worth the owner seeing |
| ↳ `configured = Cfg s` vs. what `riscvStep`/`try_step` actually reads | checked field-by-field, matches | — | — | — |
| x86-64 `C_correct_release_x86K` | Yes, `Main/JointCloseX86.lean` | — | Yes | — |
| ↳ decoder fidelity (Kraken vs real silicon) | — | — | — | x86's own `ASSUMPTIONS.md`: "the file calls itself a proposal: nano's owner has not yet reviewed and approved it" — already disclosed, not new |
| ARM64-DeepMind `C_correct_native_release_armDM` | Yes, `Main/JointCloseDM.lean` | — | Yes | — |
| **ARM64-Sail `armSail`, `C_correct_armSail`** | Yes, was proved (`Arm/sail/ArmSail/Top.lean`, removed `168bdbb74`) | — | historical — the frozen side is no longer built at all | see finding 1: only the README is stale, not the claim |

## Area 2: the command-line tools

| Theorem / hypothesis | Proved | Witness | Holds for our image | Note |
|---|---|---|---|---|
| `sort_correct`, `grep_correct`, `echo_join`, and 20 more `Correct m spec`-pattern tools | Lean-level, yes (closed, no `sorry`/`axiom`) | — | — | — |
| `nano_theorem` applied per tool (text → machine code, for whichever Lean function nano's front end actually produces) | Yes, generically, for every compiled program | — | — | this part is NOT what finding 2 is about — corrected |
| `FrontEndOk` per tool (nano's parse of the tool's *text* = the Lean function `<tool>_correct` is about) | proved for a growing subset by `Testing/trialexport` (`keep_round1_rflcheck`) — count pending from SONNET-RFL | tested only, for the rest | — | **see finding 2**, corrected scope |
| `awk_correct` | partial (disjunction: spec output or a pinned `NoRoom` message, not unconditional equality) | — | — | `awk.md` itself: POSIX chapters XBD 9/5 "NOT read" — disclosed scope limit, not a silent gap |
| Round-8 items (leading `*` in ERE, POSIX leftmost-longest grouping, `\w`/`-w` shared predicate) | reconfirmed, unchanged | — | — | not revisited beyond a sanity check; no new evidence against them |

## Area 5: RISC-V restricted (`keep_round1_restricted` @ d9d4d8c8b)

**Already found and already repaired today, before this round started**: `NanoDoes`'s premises
forgot `pmpaddr_n`, which `pmpCheck` reads at every step (`readReg pma_regions`/`pmpReadAddrReg`
style register reads that must find a bound value or the model errors, not just a PMP-semantics
argument) — fixed in `d9d4d8c8b` by adding `(∃ a, s.regs.get? .pmpaddr_n = some a)`.

Looking for more of the same shape in the same theorem, by comparing `NanoDoes`'s full premise
list against `Cfg` (`Spec/Riscv.lean`), the structure that nano's own `StartCorrect`/`Implements1`
require and that is meant to be the complete list of "everything the model needs pinned or
present": at first read `NanoDoes` seems to be missing `hart_state`, `misa`, `mcountinhibit`,
`minstretcfg`, `mideleg`/`mip`/`mie`/`sig_meip`/`sig_seip` presence, `elp`, `mseccfg`, `htif`,
`pma_regions` (the last one genuinely read by `pmaCheck`/`fetch_base`-style lemmas, confirmed by
reading `Nano/Base/Riscv/Steps/Step.lean:126-137`, a fetch lemma that takes `hpma` as an explicit
hypothesis). **This turned out NOT to be a second missing-premise bug**: `NanoDoes`'s own
`Mach s 0x0000000A00000000#64` premise is not a bare "privilege + mstatus" pair as its two
arguments suggest; `Mach` (`Testing/restricted/Restricted/WayStep.lean:18-37`) is a *structure*
that already bundles every one of those fields (`priv`, `hart`, `misa`, `mstatus`, `mie0`, `mprv`,
`sxl`, `mcountinhibit`, `minstretcfg`, `minstret`/`mideleg`/`mip`/`mie`/`sig_meip`/`sig_seip`
presence, `elp`, `mseccfg`, `htif`, `pma = some [ram]`, and `xpresent` for the general registers).
With today's `pmpaddr_n` fix, `NanoDoes`'s premises (`Mach` + `pmpcfg_n = 0` + `pmpaddr_n` present)
now match `Cfg` field for field. **Lesson applied**: do not report a name missing from a visible
hypothesis list as a missing premise without unfolding what that hypothesis actually is.

| Hypothesis of `NanoDoes` (after today's fix) | Proved | Witness | Neither |
|---|---|---|---|
| `Mach s 0x0000000A00000000#64` ⊇ all of `Cfg` but PMP | — | — | `NanoDoes` itself is stated as an **assumption** ("ASSUMED, the one link to nano", its own doc-comment), taken as a hypothesis by `Safety`/`one_round` (`KernelSafe.lean:60`, `KernelOneRound.lean:49`), not derived from nano's real, already-proved `Implements1`/`Cfg`-based theorem (`Spec/Implements1.lean`) for the concrete `decide` bytes. That instantiation has not been done. |
| pmpcfg all-zero, pmpaddr present | fixed today (`d9d4d8c8b`) | — | — |
| `NanoDoes`'s conclusion is *stronger* than what `Implements1` gives "for free" | — | — | `Implements1`'s conclusion is a bare `runsTo s (... ∧ Cfg s')`; `NanoDoes` additionally asserts, at **every** intermediate step `j < k`: PC stays inside `[I.decide, I.decideEnd)`, privilege stays Machine, and the next `try_step` always succeeds regardless of its two arguments. None of that granular per-step detail is a direct corollary of `Implements1`'s theorem as stated — closing the "ASSUMED" link would need more than instantiation. |

**Net effect on `Safety`/`one_round`**: both are proved *conditional on* `NanoDoes`, which is an
explicit, self-admitted assumption standing in for an unperformed connection to nano's real
compiler-correctness theorem. That is weaker than "proved", but it is *disclosed* as such by the
file's own doc-comment — this is a known, named gap, not a silently false theorem, now that the
register-presence half of it (today's fix) removes the part that was silently broken.

## Area 3: the trusted screen (`keep_round1_sandbox`, `TRUSTED_SCREEN.md` + `ASSUMPTIONS.md`)

This branch already keeps its own audit of this exact kind, to the same three-way standard
(proved / can-be-met-but-not-derived-from-the-real-texts / believed-with-nothing-behind-it),
in `ASSUMPTIONS.md`'s "Assumed" table (`Gate`+`Reply`, `Firm.Fixed`, `apart`, `disks`, `entered`,
`letters`+`fits`, and — the exact "for all states, there is a run" pattern this round is hunting —
`made`, `same`, `meant`, each proved *for each of the 23 programs, without a hypothesis* by
`code/x86.sh`, with the honest caveat that `code/Meets.lean`'s `assumed_met` witness proves every
other assumption satisfiable together **but not** `made`/`same`/`meant`, "since the kernel cannot
run the compiler on them." That caveat is itself the right answer to "has a witness" for those
three: there is none, by construction, and the document says so.

Independently re-read `trusted_screen` (`code/Image.lean`), `goes_on`/`never_stops`, `Assumed`,
`Gate`, `Suits`/`Able` (`proofs/Start.lean`, `proofs/Reads.lean`) looking specifically for a
register or firmware answer the step/fetch path reads that the premise lists leave out, the same
shape as the RISC-V `pmpaddr_n` bug. Found none: `Suits` (screen geometry) and `Able` (disk/line
count bounds) are the only two extra conditions `goes_on` needs beyond `Assumed`, and both are
read off the same state the theorem already quantifies over, not off some separate untracked
register. No new finding here; the document's own "Not joined to `trusted_screen`" and "What it
does not say" sections already name the real remaining gaps (`entered`'s last nine instructions,
that a firmware call ever comes back, real-processor testing) candidly enough that duplicating
them as a finding would not add anything.

## Area 4: the x86 sandbox (`keep_round1_sandbox`: `level/`, `sandbox/`, `files/`)

Same situation, to an even more exhaustive degree: `SANDBOX.md`'s own numbered "What has to be
believed" table (10 rows) and its "Proved" section already track, per theorem, exactly what this
round asks for — including explicit witness-only items (`gate_met`, `loaded_met`, `it_runs`: "Not
proved: that one of them comes to the prompt") and explicit *not*-even-witnessed items (`Pair`,
that the firmware answers alike to the same question in two machines; `Crossed`, the
processor-semantics link for `ring.S`, admittedly unprovable against any model the project has:
"Kraken has no words for `iretq`, `xsave`, ... a model of them, written for this proof, would
itself be an assumption"). The document even flags its own near-miss: `kraken_never` was
vacuously true before `d1e791329` ("Is a promise fulfilled already where it begins?", found by
an independent reader) — exactly the failure mode this round is looking for, already caught and
fixed by the x86 side's own process.

(SANDBOX's own round-nine find, for the record: `Passes.beyond`/`Crossed.beyond`/`Obey` for
record 9 looked false — the processor sets "accessed"/"busy" marks in the segment table that the
plain statement of "ring 3 changes no byte behind 288 MiB" does not exclude — but it is not false:
`State` in `proofs/Rounds.lean` masks those three marks out of the comparison **in a comment**, not
in the compared value itself. A real instance of the fourth category above: true only with a
reading that stands in a comment elsewhere, a gap in what the statement *says*, not a false claim.)

`level/` (`Level.lean`, `way.S`) is a separate, explicitly **not yet live** design ("No part of
the sandbox uses it yet; `sandbox/ring.S` is as it was") for replacing `ring.S` — it already
discloses its own open end ("Not covered: the start... No proof speaks of it") and is not wired
into any promise yet, so there is nothing to certify false there.

Spot-checked `Obey`'s own completeness (the record-by-record "machine reads/writes nothing but
what `Obey` says" claim that everything else rests on) against what `obey.py` actually compares
(288 MiB, all blocks of two disks, BOSS and gates minus three processor-written marks) and found
it consistent with what the theorems claim to cover. No new finding in this area either: its own
self-audit is already more thorough than an outside first pass would be, and it already names its
real remaining gaps rather than hiding them.

