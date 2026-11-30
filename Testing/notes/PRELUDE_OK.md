# PRELUDE_OK: can `accPre` become a proved theorem by kernel evaluation? (spike, 2026-11-30)

Branch `keep_round1_prelude-ok`, off `keep_round1_close-b`. Files: `Testing/prelude_ok/` (harness, the con-leche
patch, a README with the commands). Box: 4 cores, 15 GB RAM, Lean 4.35.0-rc3, con-leche @3b37939 + local surgery.
Every number below was measured on that box unless it says "estimate". No sorry / admit / native_decide / new axiom.

## 1. Answer

**No, not as planned. Yes for all but a handful of records.**

* Lean's kernel can evaluate con-leche's checker, one theorem per record, with std axioms only. 1128 of the 1140
  records of the shrunk-floor stream were checked that way (§5): 77 minutes of kernel CPU in total, median 2.1 s.
* 12 records are not shown to fit in this box's 15 GB: 7 ordinary ones and `Nat.div` (both measured: memory cap
  hit), and the pin records `Nat.mod`, `Nat.land`, `Nat.lor`, `Nat.shiftLeft` (not run in the kernel; `Nat.mod` and
  `Nat.land` take 2× and 19× `Nat.div`'s interpreted time). They run out of memory, not time. The pin records are in
  every closure of the roots, so no proof rewrite removes them.
* The shrink does much less than PRELUDE_IN expected: 2442 → 1193 records at best, not ~250–570 (§3).
* CPU time is over the 1-hour mark (§7), and 12 records need more memory than the box has, or are unmeasured. I stopped
  before the full theorem, as the plan says.

## 2. What works: the uncached fold in the kernel

Route: not `Cached.checkDecls`, but the pure fold `checkDeclsPure`, one record at a time:

    step env d := checkDecl .verified (fueledOps .verified F) natOpPinSets env d          (F = 100000)
    S_i : step E_i D_i = .ok E_{i+1}     := Eq.refl _          -- kernel evaluates the checker
    E_{i+1} := ⟨new constants ++ E_i.consts⟩                   -- literal, shared tail

`D_i`, `E_i` are closed terms quoted by a derived `ToExpr` (`Quote.lean`); the theorems are added with
`Environment.addDeclCore` (kernel only, no elaborator). The steps chain by `List.foldlM_cons` (`Chain.lean`).
con-leche already proves soundness of this fold (`Model.checkDeclsPure_sound_of`, `Model/Fold.lean:221`), so no
cached run is needed for a `Model`.

Demo, checked (`P60.lean`, 37 s wall, 24.6 s of it kernel):

    P60.ok    : checkDeclsPure .verified (fueledOps .verified F) natOpPinSets P60.L0 = .ok P60.E60
    P60.model : Nonempty (ConLeche.Model V P60.E60)            -- no acceptance hypothesis
    #print axioms: propext, Classical.choice, Quot.sound       -- both

`P60.L0` is the first 60 records of the prepared tinyg stream (Eq, Nat, …, UInt64, `Nat.le.below`; 118 constants).

This theorem is about `checkDeclsPure`, not about `Cached.checkDecls`. `accPre` as written (cached fold) is NOT what
gets proved. The bridge's readers of `acc` (`stores_of_accepted`, `natLit_of_accepted`, `indStored_blocks`,
`eq_stored`, `find_none_of_skel`) would have to be restated over the literal env or the pure fold (PRELUDE_IN §5
estimated 1 day; not started).

## 3. Shrink: measured closure sizes (`T7.lean`)

Over the prepared stream (2444 records), roots = the 146 export names of `TinyG.lean`:

| closure | records |
|---|---|
| A. everything followed | 2442 (1324 thm, 984 def, 127 ind blocks) |
| B. types only | 251 |
| C. types + def values, no theorem proof followed | 512 |
| **D. all values except the root theorems' own proofs** | **1193** (547 thm, 568 def, 72 ind blocks) |

D is the floor for "rewrite TinyG's root lemmas with elementary terms": what remains if all 129 root proofs
referenced nothing new. PRELUDE_IN's 574 (C here) is not reachable that way, because the definitions' values use
core theorems (WF proofs, `decide` instances, `Nat.Internal.Linear`), and each of those must be in the stream with
its proof.

35 of the 129 root proofs add records over D. Ten account for almost all of it (they overlap; each alone adds):
`rd_cons_s` +754, `br_sub64` +740, `u8_u64` +731, `mod2_ss` +724, `div2_ss` +724, `ite_lt_gen` / `ite_lt` +678,
`ite_ltN_gen` +655, `mod_small` +649, `ite_beq_gen` +437. The other 25 add ≤ 39 each.

I did NOT rewrite any proof. The kernel run in §5 is on D' = D with the 53 root theorems dropped whose proofs
leave D (directly or through another dropped one): 1140 records, 1355 constants, dependency-closed, accepted by the
cached native checker. The real shrunk prelude is D' plus those 53 theorems with new proofs plus whatever the new
proofs need, so 1193 records is a lower bound.

All 13 pinned Nat operations that tinyg declares stay in D, the six div-class ones included.

## 4. Surgery on con-leche (`conleche-prelude-ok-surgery.patch`, 8 files, +111 −37)

Local branch `prelude-ok-kernel` (I cannot push to the con-leche repository; the patch is committed here).
`lake build ConLeche.MainTheorem` succeeds with all of it (544 jobs, 7 min on this box).

1. `mixHashK` / `strHashK` / `litHashK` (CLOSE-A's patch, unchanged). Not re-tested whether the pure route needs it.
2. `FEnv.idx : Std.HashMap Name (Nat × ConstantInfo)` → `NIdx` (association list, `ConLeche/Kernel/FEnv.lean`).
   Reason: the pure path builds `mkFEnv env` for every non-pinned inductive block, and `Std.HashMap` indexes
   buckets by `USize` (`System.Platform.getNumBits` is opaque). Four proof sites changed
   (`Verify/EnvBound`, `Verify/Cached/BlockOverlay`, `Verify/Cached/ParInstall`): two lemma renames and one simp lemma.
   Cost: the native checker's lookups become linear (the cached run of 1140 records takes 226 s interpreted).
3. `Expr.instantiateList`: termination measure `(vs.length, sizeOf e)` → `sizeK e + sizeKs vs` (a `Nat`).
4. `Level.leqCore` / `rest` / `imaxRules` / `byCases`: explicit measures `4 * fuel + k`.
   Reason for 3 and 4: Lean 4.35 wraps the well-foundedness proof of a non-`Nat` measure in `Lean.opaqueId`, which
   the kernel never unfolds; a `Nat` measure elaborates to `WellFounded.Nat.fix`, which it reduces.

Not needed on this route: any change under `ConLeche/Cached/` (the memo tables), the `csimp`-swapped fast walks
(the kernel sees the pure definitions), the parser (records are given as terms).
`Scan.lean` lists what is left in the closure of `step` that the kernel cannot unfold: `String.Internal.append`
(error messages only) and `System.Platform.getNumBits` (not reached in any record checked here).

## 5. Kernel time per record

First 60 records, env from the interpreted pure fold (`P60.lean`): total 24.6 s; median 0.20 s, p90 0.79 s,
max 3.8 s (`Nat.le.below`). The nine basis records take 13–56 ms.

Stream D' (1140 records), env literals sliced from the cached native run (`H3.lean` `run3`, `T8.lean`), three
processes in parallel, so wall-clock per record is inflated by contention:

| | |
|---|---|
| records | 1140 |
| kernel-checked | 1123, total 4634 s CPU (77 min), mean 4.1 s, median 2.1 s, p90 9.0 s, p99 27.9 s, max 100 s |
| under 1 s / over 10 s / over 30 s | 297 / 97 / 11 |
| `Quot` records (slicing artefact, §9; 13–37 ms each in `P60`) | 4 |
| over the 12.5 GB cap or OOM-killed | 7 (§6b) |
| div-class pin records, excluded from this run | 6 (§6a; `Nat.shiftRight` passes alone: 16 s, 3.5 GB) |

By position in the stream (the environment grows from 0 to 1355 constants):

| records | checked | sum | mean | max |
|---|---|---|---|---|
| 0–299 | 294 | 381 s | 1.3 s | 27.9 s |
| 300–599 | 298 | 892 s | 3.0 s | 25.8 s |
| 600–899 | 300 | 1756 s | 5.9 s | 100 s |
| 900–1139 | 231 | 1605 s | 6.9 s | 98.7 s |

Slowest that passed: `Nat.bitwise._unary.eq_def` 100 s (12.7 GB peak, run alone), `Nat.Internal.Linear.Expr.denote_toPoly_go`
99 s (10.4 GB), `…ExprCnstr.denote_toNormPoly` 85 s (9.5 GB), `…Poly.denote_insert._f` 62 s. Most records stay
under 3 GB.

Against the *interpreted* pure checker on the same records (685 matched by name with `T4.lean`): 6× overall, 36×
on records under 100 ms, 2.6× on records over 2 s (`Nat.modCore_eq` 13.8 s interpreted / 24.9 s kernel,
`Nat.div_eq_ite` 11.3 / 27.9). CLOSE-A's 10^5–10^6× guess
(from a UInt64 hash loop) does not apply to this route: the pure path does almost no hashing.

Per-record cost grows with the environment (lookups are linear scans with string comparison) and with the size
of the record's proof term.

## 6. The blockers

**(a) Div-class pin records.** `checkDecl` on `Nat.div`, `Nat.mod`, `Nat.land`, … checks the stored value against
the pin and type-checks the pin's certificate proofs (`checkDivModCerts`), with no memoisation in the pure path.
Interpreted pure step, measured (`T4.lean`, under contention):

| record | interpreted pure step |
|---|---|
| `Nat.div` | 114 s (118.7 s with pin variant 0 alone; variants 1 and 2 reject after 39.5 s and 34.7 s, they are tried after it) |
| `Nat.mod` | 234 s |
| `Nat.land` | 2146 s (36 min) |
| `Nat.shiftRight` | 3.4 s |
| `Nat.gcd` (in the full stream, not in D) | 218 s |
| `Nat.lor`, `Nat.shiftLeft` | not measured (T4 hit its 100-minute limit at record 1531 of 2444) |

In the kernel (`H5.lean` `solo`, the record alone in its process, cancel at 13 GB):

| record | kernel |
|---|---|
| `Nat.shiftRight` | OK, 16.1 s, 3.5 GB peak |
| `Nat.div` | cancelled at the 13 GB cap after 115 s, not finished (an earlier uncapped run, sharing the box, was at 13.7 GB after 3.5 min) |
| `Nat.mod`, `Nat.land`, `Nat.lor`, `Nat.shiftLeft` | not run |
 The kernel keeps every intermediate term in its caches for the duration of one declaration.
Estimate, low confidence: memory grew at about 100 MB per second of kernel time; at the 2–3× ratio above `Nat.div`
needs 4–6 minutes and 25–40 GB, `Nat.mod` twice that, `Nat.land` 1–2 hours and several hundred GB. None of that
is measured.

**(b) Seven ordinary records exceed memory** when run in a process of their own (watchdog: cancel at 12.5 GB RSS or
150 s; all seven hit the memory cap first, and #979 was OOM-killed before the cap existed):
`Nat.Internal.Linear.Poly.of_denote_eq_cancelAux` (D' #979), `…Poly.denote_eq_cancelAux` (#982),
`…Poly.of_denote_le_cancelAux` (#1003), `…Poly.denote_le_cancelAux` (#1009), `Nat.mul_add_div._f` (#1014),
`Nat.testBit_bitwise` (#1016), `Nat.bitwise_lt_two_pow` (#1045). #1014 started right after an 85 s / 9.5 GB record
whose memory may not have been returned yet, so that one is uncertain. These are core lemmas that definitions in
the roots' closure use (`Nat.Linear` normalisation, bitwise); a rewrite of TinyG's own proofs does not remove them.

**(c) Not the cached fold.** See §2: the bridge side still has to be restated.

Ways past (a)/(b), none tried:
1. A machine with 256–512 GB RAM. One-off cost per prelude change; the per-record theorems are independent, so they
   parallelise and Lake caches them.
2. Decompose a pin record: one kernel theorem per certificate (`inferType` of one proof, one `isDefEq`), then a
   hand proof that rebuilds `checkDecl … = .ok` from them. Needs unfolding lemmas for `checkDecl`'s `defnDecl` arm.
   Estimate 2–4 days; memory per certificate unknown.
3. Kernel-evaluate the *cached* check for the heavy records. Needs the `Std.HashMap` surgery under `Cached/`
   (CLOSE-A: 5–10 days) and a soundness path for a mixed fold, which con-leche does not have.
4. Remove the div-class operations from the roots' type closure (statements without `%`, `/`, `&&&`, UInt64 ops).
   That changes what the prelude says and is outside this task.

## 7. Extrapolation

Measured, not extrapolated: stream D' (the floor of the shrunk prelude) = 77 min kernel CPU for 1128 of 1140 records;
on 4 cores about 20–25 min wall, since the per-record theorems are independent. That is already over the 1-hour CPU
mark before the 12 heavy records.

Estimates:
* Shrunk prelude actually written (D' + 53 rewritten root theorems + their new dependencies): 80–100 min CPU plus
  the 12 heavy records. Medium confidence for the ordinary part, none for the heavy part.
* Full tinyg stream as it is (2442 records): the interpreted pure fold takes 2723 s for the first 1526 non-pin
  records (`T4.lean`; records 1140–1530 average 4.9 s each interpreted, against 0.4 s before). At the measured 2.6–6×
  that is 2–4.5 hours of kernel CPU for those 1526, and the last 900 records are the omega-heavy ones. Single
  omega proof terms are far beyond the memory limit: `u8_u64._proof_1_1` 540 s interpreted, `Int.add_mul_ediv_right`
  302 s, `ite_lt._proof_1_1/2` 105 s each (for scale: 100 s of kernel time went with 12.7 GB above).
  So the unshrunk stream is not feasible on this box; the ten omega root proofs of §3 must be rewritten first.
* Heavy records: §6a. Not measured to completion.

## 8. Feasibility

* Whole prelude proved in the kernel within about an hour on a 15 GB box: **no**.
* The shrunk-floor stream except 12 records: **yes**, measured (77 min CPU, about 20–25 min on 4 cores).
* The 12: unknown; needs option 1 or 2 of §6. Until then `accPre` stays, or shrinks to per-record acceptance
  hypotheses `step E_i D_i = .ok E_{i+1}` for those 12 `i` with everything else proved. That weaker form is
  buildable from what is here but was not built, and it also needs the rewrite of the root proofs (§3) and the
  restating of the bridge's readers of `acc` (§2).

## 9. Not done / not checked

* No root proof was rewritten; §3's D is a floor, not an achieved stream.
* The full theorem was not attempted. `P60` is a 60-record prefix, and it is the only chained, end-to-end theorem.
  The 1123 step theorems of §5 were each accepted by the kernel inside measurement processes and then discarded;
  they are not chained and no olean holds them.
* `pre` in CLOSE-B is tinyg minus `m`/`m_eq` plus `Close.preludeX`; all runs here are on tinyg's prepared stream
  (the bridge package was not built in this session).
* `run3` slices the env by declared names; the four `Quot` records fail under it because the pinned quotient block
  installs at the first one. They pass in `P60` (env from the pure fold). No other record failed for that reason.
* Timings in §5 come from 3 concurrent processes on 4 cores plus one background run for records below about #830,
  and from a single process above; treat them as ±30%. Raw logs: `Testing/prelude_ok/logs/` (`stats.py` recomputes
  the tables).
* Memory figures are process RSS sampled every 200 ms, including about 1.6 GB of imports and literals.
* Whether surgery 1 (hashes) is needed on the pure route was not tested separately.
* The con-leche fork lives only as a patch in this repository.
