# DECISIONS_TYPES: the next language features, and what needs the owner

Docs only. Branch `keep_round1_plantypes` from `keep_round1_final-green` @ 52b8f82f. Nothing was built or run.
Sources: FEATURE_BLOCKERS.md (#1 #2 #4 #5 #8 #12 #20 #26), ROADMAP.md (LANE, DESIGN DECISIONS, Invariants, CONSOLIDATION),
MEMORY_DESIGN.md §2/§8 (branch `keep_round1_memory-design`), SPEC_REVIEW_PACKET.md (branch `keep_round1_specpacket`), Spec/,
Main/Joint.lean, Nano/Main/SemCore.lean, Nano/Parser/ParSpec.lean, Nano/Expr/{ExprSpec,Correct,Entry}.lean, Nano/Base/OpTab.lean,
bridge/Bridge/{GenBits,Close/Prelude}.lean, Testing/denotes_real/TinyG.lean. con-agua was not consulted (timebox).
**Guess** marks an estimate; agent-weeks include self-host regeneration and gates.

## Decisions needed from you

**Answered 2026-12-26:** D1 yes (temporary, see MUST_FIX_NAT_64BIT.md), D4 yes, D7 yes. D2 and D3 wait for the
structure trial. Details: ROADMAP.md, OWNER DECISIONS.

| # | question (answer in one line) | recommendation |
|--:|---|---|
| D1 | When an exact `Nat` / `Int` result does not fit in 64 bits, may the program stop with the existing capacity stop (`Stop.cap`, status −2), so `NoCap` covers it and the headline text stays as it is? | **yes** (alternatives: a new premise + status code; or big numbers on the heap) |
| D2 | May the trusted emitter (`emitXs`) translate user structures to nested `Prod` and enums to `UInt64` tags for now, so con-leche sees no user `inductive` declarations? | **yes, as stage 1**; real `inductive` declarations later (MEMORY_DESIGN §8 Q2 (c)) |
| D3 | Projections `s.f`: emit them as `casesOn` (no `.proj` support in the bridge)? | **yes** (MEMORY_DESIGN §8 Q3 (b)) |
| D4 | May core `Option` be added to the fixed prelude (tinyg re-exported, new sha256, `check_prelude.sh` re-run)? | **yes** |
| D5 | Signed integers: Lean `Int` under D1's rule, or only `Int64` (wraps, no new rule)? | **`Int`** (that is what lean-align uses); `Int64` can follow cheaply |
| D6 | Leave out `USize` (its width is not fixed in Lean's logic)? | **yes** |
| D7 | May this type work change `ParSpec` / `emitXs` / `SemCore` before they move into Spec/ (CONSOLIDATION says move first)? | move first if the Spec session is near; otherwise allow (f) and (e) now and hold the rest |
| D8 | Order: (f) shifts → (e) `UInt32`/`8`/`16` → (a)+(b) structures and enums → (g) `Option` → (c) `Nat`/`Bool` → (d) `Int`? | **yes** |

None of (a)–(g) needs a change to the frozen Spec/ files: the entry is `List UInt8 → List UInt8` (`Computes`,
`CompileCorrect`), so types inside a program never reach Spec/Top.lean or Spec/Alloc.lean. What they change is the
trusted-but-not-frozen layer that `nano_theorem` names: `ParSpec` (grammar and typing), `SemCore` (`Sem`), `emitXs` (which
Lean term a source means), and the prelude fact `PreludeOk` (SPEC_REVIEW_PACKET §5a).

## The one design fact that keeps most of this cheap

nano's IR is untyped: `Nd` carries only slot widths, and Gen's width pass "fails loudly, the IR carries no types"
(Nano/Codegen/Gen.lean header). Pairs already exist end to end (`Sh.p`, `UInt64 × UInt64`, `(a, b)`, `let (u, v) := p`;
emitted as `Prod.mk` / `Prod.casesOn`; unboxed slots side by side). So every type below can be **lowered in the front end
to existing `Nd` forms** (words, pairs, `bin`, `ite`), while the emitter emits Lean's term (`UInt8.add`, `Option.some`, …).
Then `Gen`, the J instructions and the three back ends (Sail RISC-V, DeepMind ARM, Kraken x86) do not change: FEATURE_BLOCKERS
notes that only new J kinds or codegen forms cost three targets. The link "the lowered `Nd` computes what Lean's term
means" is a proof (`ev_sem` direction: Ev of the emitted term ⇒ `Sem` value, unless `Sem` stops with `.cap`), not a new
trust item. Layers touched per feature, typically: lexer, `ParSpec` + the hand-proved parser and its `ParInv*` proofs, the
nano-source parser (self-hosting: B2 regenerated, B3 = B2), `ExprSpec`/`Emit`, `Ev`/`R` (Nano/Expr/Correct.lean), the bridge
(`Gen*`, `NanoDen`, typing), and prelude lemmas (TinyG.lean, `PreludeX`). The `enum_lemmas` gadget (ENUM_GADGET.md) makes
per-operator bridge lemmas one table row each.

Exceptions: an overflow stop (D1) needs one new `Sem` step and one Gen case (a branch to the existing capacity exit, words
6–10, built from existing J kinds). Signed division can be composed from `divu` and branches (slow but no new J kind).

## (a) Non-recursive structures (FEATURE_BLOCKERS #1; with #4: needed by 300 book decls, alone 31; lean-align ~135)

Owner: D2 (where the type's meaning comes from), D3 (projections). Engineering: parser (`structure … where`, `S.mk`,
`⟨a, b⟩`, `{ x := … }`, `s.f`), nominal typing in `ParSpec` (two structures with the same field shapes must stay different
types, or nano accepts programs Lean rejects), slot layout = `Sh.p` nests.

| option | consequence |
|---|---|
| A1 emitter translates `S` to nested `Prod`, `s.f` to `Prod.casesOn` | no con-leche or prelude change; headline text unchanged; trusted `emitXs` now contains a translation that is not Lean's elaboration (today it already emits `Prod.casesOn` / `Nat.casesOn` directly where Lean makes `match_1` helpers, so it is not literal now either). The planned Expr spot check (ROADMAP "Expr side output") would need a structure→`Prod` normalisation. Risk: nested `Prod` hit a universe mismatch (`Sort 1` vs `Sort (max 1 1)`) and `--verified` timeouts on `Prod.casesOn` (MEMORY_DESIGN §1, DENOTES_GENERAL); a 16-field `GW` is 15 nested pairs. Guess 2–3 agent-weeks. |
| A2 emitted stream carries the `structure`/`inductive` declarations; `S.casesOn` iota stored like `pcases_mk` | the meaning link is to the user's own type; needs user inductives in `envClose` / `close_prog` / `ModelExists2` and `IndStored` for program inductives; con-leche lists user inductives + `casesOn` as its first Kernel-tier gap. Statement definitions (`EmittedModel`, `envClose`) likely change. Guess 6–10 agent-weeks, partly in con-leche. |
| A3 A1 now, A2 later | A1's cost now; A2's later work replaces the emitter rule, not the codegen |

Recommend A3. Unblocks: with (b), the largest bucket in the book survey (31 alone).

## (b) Enums: tag-only inductives with `match` on constructors (#4: ~22 book rows; lean-align 24, `Tag` 9 ctors)

Owner: D2 again (same question). Engineering: `inductive T | a | b …` with no fields, `deriving` clauses only as Lean
accepts them, `match` with every constructor or `_`, `==` (Lean requires `deriving BEq`/`DecidableEq`; nano must require it too).

| option | consequence |
|---|---|
| B1 tag word: emitter emits `UInt64` numerals for constructors, `match` as an `ite` chain on `==` | zero bridge/prelude work beyond what exists; same trust trade-off as A1; `Sh.uw` slot. Guess 1–2 agent-weeks. |
| B2 emit `inductive T` and `T.casesOn` | as A2, smaller (no fields); still needs program inductives in con-leche. Guess 4–6 agent-weeks. |
| B3 encode as `Fin n` | prelude grows, `Fin` match is awkward; no advantage over B1 |

Recommend B1 now (with A1), B2 together with A2. Enums with fields (non-recursive sums) are MEMORY_DESIGN S3 (tag + union).

## (c) `Nat` as `UInt64`, `Bool` as 0/1 (#2: ~17 alone, 4 of 6 book_u64 rows; needs #3 comparisons first)

`Bool` needs no owner decision: Lean's `Bool` is in the prelude (`cond`, `deceq_bool`, `bool_sep`), the value is a 0/1 word,
`if b then` is Lean's `ite (b = true)`, `match b` is `Bool.casesOn`. But it is useless without `&& || !` and `> >= <= !=`,
which is #3, tried and stopped as multi-day (`CmpTab`, 6–10 days, TABLES.md Part 2).

`Nat` needs D1. Lean `Nat` is exact; `UInt64` wraps. Silent wrap would break Invariant 1 (nano-accepts ⇒ Lean agrees), so
it is not an option. Today `Nat` is fuel only, stored as a word with `R .nt : u.toNat = k`, so the representation exists.

| option | consequence |
|---|---|
| C1 checked ops; overflow = `Stop.cap` | `NoCap`'s text is unchanged, its meaning widens ("does not stop at a capacity": buffer κ or 64-bit `Nat`); the machine returns status −2 as it does for κ; `CompileRuns`-style behaviour unchanged. One new `Sem` check node + one Gen case (existing J kinds: add carry = `a+b < a`; mul = `b ≠ 0 ∧ (a*b)/b ≠ a`; `<<<` = `k ≥ 64 ∨ (a<<<k)>>>k ≠ a`). `-` is truncating in Lean: lowered to `if a < b then 0 else a - b`. Guess 2–3 agent-weeks after #3. |
| C2 checked ops, own premise `NoOvf` and own status −3 | clearer to a reader; `nano_theorem` text changes (owner re-reads the statement; pins regenerated); same proof cost + statement churn |
| C3 big `Nat` on the heap | exact, no premise; needs the allocator (MEMORY_DESIGN S2) and heap cells; months. con-leche-in-nano will need it eventually (ROADMAP Invariant 2 lists "big Nat") |

Recommend C1 now; C3 when the allocator exists. Note: shifts on `Nat` are not mod 64 (unlike `UInt64`), so C1 must check them.

## (d) `Int` (#8: needed by 44, alone 2; lean-align ~1,470, the first lean-align blocker)

Owner: D5 (and D1 if `Int`). Engineering, fixed by Lean: signed `<` (J `blt` kind 15 is already translated on all three
targets; the parser can lower to the 2^63-bias idiom Gen already maps to `blt`); `/ %` rounding: I believe Lean's
`Int` `/`/`%` are Euclidean (`Int.ediv`/`Int.emod`) while RISC-V/ARM/x86 divide truncating — **verify with
`#eval (-7 : Int) / 2` (Euclidean: −4) before work**; casts `Int.ofNat`, `toNat`, `natAbs`, negative literals.

| option | consequence |
|---|---|
| D-i `Int` as checked 64-bit two's complement, overflow = `Stop.cap` (D1) | real programs compile as written; reuses C1's check node; `Int` constants into the prelude; `V` gets an `Int` value, `R` uses `BitVec.toInt`. Guess 2–3 agent-weeks. |
| D-ii only `Int64` | no overflow rule (wraps, like `UInt64`); users rewrite `Int` → `Int64`; prelude needs `Int64` (core; check that 4.35.0-rc3 tinyg/con-leche take it). Guess 1.5–2 agent-weeks. |
| D-iii big `Int` | as C3 |

Recommend D-i; D-ii is a small follow-up if wanted. Does not need memory work.

## (e) `UInt8`/`UInt16`/`UInt32` (#12: book 3 alone 3; lean-align `UInt32` ~930, `UInt8` ~140; CRC-32 target)

No semantic decision: Lean fixes wrap mod 2^k, and `<<<`/`>>>` shift by `b % k`. Only D6 (`USize`: Lean's
`USize.size` depends on `System.Platform.numBits`, which the kernel cannot evaluate, so con-leche cannot fix its meaning).
Engineering: one `Sh` leaf per width (or one leaf with a width field), value = zero-extended word, mask after `+ - * <<<`
(lowered to `&&& (2^k−1)`, existing op 4), conversions `toUInt64`/`toUInt8`/…, one emitter constant column per width and
one bridge lemma row per operator (`enum_lemmas`; `UInt8` is already a prelude type). Cost: a new `Sh` constructor touches
every match on `Sh` (`width`, `shTy`, `tyShape`, `R`, parser invariant). Guess 1.5–3 agent-weeks for all three widths;
`UInt32` alone ~1–1.5. Recommend: `UInt32` first, then 8/16 in the same pattern.

## (f) Variable shift amounts (#20: NN-1 5 probes; PRELUDE_MATH's popcount/clz worked around it)

Engineering only. By reading (not built): the restriction is in the parser — `ParSpec.pLoop` accepts `<<<`/`>>>` only with
`.num k` on the right (ParSpec.lean:191-194, and the `#guard` "shift by a variable" rejection). `Sem` uses OpTab's `lean`
`(· <<< ·)` for any operand; Lean's `UInt64` shift is mod 64, as are RISC-V `sll`, AArch64 `lslv` and x86 `shl r, cl`;
Gen's BIN is register-register; the bridge's `br_shl64` already has `% 64`. So: parser spec + hand-proved parser + nano
parser source + `ParInv` proofs; no Sem, Gen or back-end change. Guess 3–6 agent-days (front-end changes have run
"multi-day" before, FRONTNARROW). Recommend first: smallest, no decision, and it exercises the pipeline.

## (g) `Option` over scalars (#5: needed by 101, alone 3; lean-align ~790)

Owner: D4 (prelude growth). Layout: tag word + payload slots (MEMORY_DESIGN §2 / §8 Q1 (a)), i.e. `Sh.p uw T` in the IR.

| option | consequence |
|---|---|
| G1 core `Option` in the fixed prelude; emit `Option.none`/`some`/`Option.casesOn`; two stored iota equations | Lean's own terms; tinyg re-exported (new sha256 pinned in Close/Prelude.lean), `check_prelude.sh` re-run (a run, not a kernel proof: unchanged trust kind), `IndStored` list grows by one. Guess 1–2 agent-weeks after (a). |
| G2 emitter encodes `Option T` as `UInt64 × T` (as A1) | no prelude change; `none`'s payload needs a default value; further from Lean's term than A1 |

Recommend G1. Library functions that take closures (`Option.map`, `bind`) wait for #17; `getD`, `isSome`, `get!` can be
nano-source prelude definitions like the math library (#25), proved against Lean's.

## Order of work (each step passes the gates; guesses)

1. **(f)** variable shifts: 3–6 days. No decision.
2. **(e)** `UInt32`, then `UInt8`/`UInt16`: 1.5–3 weeks. D6 only.
3. **(a)+(b)** structures as `Prod`, enums as tags (A1/B1): 3–5 weeks together. D2, D3. Largest book unblock (31 alone, 300 needed-by).
4. **(g)** `Option` (G1): 1–2 weeks. D4.
5. **#3** comparisons/boolean ops (`CmpTab`, 6–10 days, stopped before), then **(c)** `Bool` and checked `Nat` (C1): 3–4 weeks. D1.
6. **(d)** `Int` (D-i): 2–3 weeks; reuses step 5's check node. D1, D5.
Later: A2/B2 (real inductive declarations, with con-leche), C3/D-iii (big numbers, after MEMORY_DESIGN S2), #26 limits
(511 defs, 16,384 nodes, frame ≤ 250 words: lean-align part 1 alone has ≈1,300 defs; a Spec-adjacent owner question
tied to MEMORY_DESIGN Q9).

What this does not change: the headline statements (with D1 = C1, D2 = A1/B1), Spec/, the back ends, the trust kinds.
What grows in the trusted layer: `ParSpec`'s grammar and types, `emitXs`'s rules (including the A1/B1 translations), the
prelude export. If D7 = "move first", all of that is re-frozen once in the Spec session instead of changing while unfrozen.
