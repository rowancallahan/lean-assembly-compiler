# MEMORY_DESIGN: value layout (A7), allocation, proof-gated memory, bounds

Design note for owner decisions. No code. Branch `keep_round1_memory-design`, based on `keep_round1_backend-bridgediv` @ 71056c0d.
The standing rules still apply:
- nano stays self-hosting: everything compiled into a binary is nano source that B2 compiles.
- Every accepted program keeps its Expr side channel and its con-leche denotation.
- `Spec/` changes need the owner.

Section 1 is the current state, with file:line references (checked at 71056c0d). Sections 2–7 are proposals. Section 8 lists the decisions.

## 1. Today

| aspect | fact | where |
|---|---|---|
| shapes | `Sh = uw \| bf \| ls \| nt \| p a b`: UInt64, buffer (`List UInt64`), byte list, Nat (fuel only), pair | Nano/Parser/ParSpec.lean:53-54 |
| pairs | unboxed: the components' slots side by side; `Prod.mk` / `Prod.casesOn` in the Expr; `pcases_mk` comes from PreludeX, not tinyg | ExprSpec.lean:244-263; bridge/Bridge/Close/PreludeX.lean:25-27, 100 |
| buffers | `Buf := List UInt64` in the semantics; at run time a heap block `[len][cap][κ words]` | Nano/Main/Prelude.lean:10-15; Nano/Run/HeapEV.lean:112-125 |
| capacity | one global κC = 2^21 words. BNEW reserves `(κ+2)·8` bytes, about 16 MiB per `bnew`. A push past κ is `.error .cap`, ruled out by the `NoCap` premise | Nano/Main/Sem.lean:52-53, 139; Nano/Codegen/Gen.lean:34, 150-156; Nano/Expr/Entry.lean:25 |
| freeing | none: the heap top only grows. A program with one `bnew` per DP row fails at about 64 rows | Nano/Codegen/Gen.lean:150-156; BACKEND_GROWTH.md:10 |
| in-place update | BSET / BPUSH / PUT write in place. This is sound because ownership stage `o41` accepts only `OwnSpec.Linear` programs (buffers affine; borrowed only by bsize/bget/read-only params). Kind inference is an unverified heuristic; the verify pass `chk` is proved (`o41_sound`) | Nano/Ownership/Own.lean:1-8; OwnSpec.lean:173-182; OwnP30.lean:46-48 |
| spec bounds | `inputSmall : input.length ≤ 2^20`; `memoryNeeded compiled input ≤ call.workLength`; output `≤ call.outputLength`. `AllocSpec` (block inside work, apart from blocks in use) already exists and fixes no implementation | Spec/Top.lean:79; Spec/Alloc.lean:42-61, 132-140 |
| joint theorem | per-run premises: `compile … = some compiled`, `NoCap`, `StartCorrect`, `memoryNeeded ≤ workLength` | Main/Joint.lean:401-411 |
| con-leche side | inductives in the bridge: `List`, `UInt8`, `UInt64` (`IndStored` is a hypothesis), and `Prod` via PreludeX. No Option, no user inductive, no `.proj` (the scope checks reject it) | bridge/Bridge/Real/NanoDen.lean:47-61; GenScope.lean:25 |
| known limits | typing nested pairs hits a universe mismatch (`Sort 1` vs `Sort (max 1 1)`). Equations exposing `Prod.casesOn` on an expensive closed scrutinee time out under `--verified` unless the defs are stored lifted | DENOTES_GENERAL.md:579-580, 460-489 |

So two of the owner's ideas are already partly in place. Pairs are unboxed. Destructive update is gated by a checked discipline: the ownership stage is a proved checker that admits in-place code.

## 2. Value layout for A7 shapes

Principle: nano's subset is monomorphic, so the layout is a function of the static type. Each type `T` gets a flat width `|T|` in 8-byte slots. A value is either unboxed, meaning `|T|` slots held where a pair's slots are held today, or boxed, meaning one slot holding a heap address. Unboxed values never touch the heap.

| shape | layout | width | heap? |
|---|---|---|---|
| `UInt64`, `Nat` (fuel) | 1 slot | 1 | no |
| non-recursive structure `S` (fields of any non-recursive shape) | fields side by side, as `Prod` today; a projection is a slot offset; `S.mk` is the pushes | Σ\|fieldᵢ\| | no |
| `Option T`, T non-recursive | tag slot (0 none / 1 some), then \|T\| payload slots (zeros when none) | 1 + \|T\| | no |
| non-recursive sum type with ctors c₀..cₙ | tag slot, then max \|payloadᵢ\| slots (an unboxed union) | 1 + max | no, up to a width cap W (proposal: W = 8 slots); above W, box it |
| `Buf` (`List UInt64` / `Array UInt64`) | 1 slot = address of `[len][cap][data]` | 1 | yes |
| arrays of arrays (`Array (Array UInt64)`) | outer buffer of addresses; each inner buffer is owned by the outer (§3, ownership) | 1 | yes |
| recursive inductives (trees, `List T` of non-words) | 1 slot = address of a cell `[header][fields]`; header = ctor tag (low 8 bits) and field count; fields are unboxed if non-recursive, else addresses | 1 | yes (later stage) |

Header/tag format for heap cells: one 64-bit header word holding:
- `tag` (8 bits),
- `nfields` (16 bits),
- for buffers, the existing `[len][cap]` pair (kept as is, so BGET/BSET/BPUSH do not change).

There are no RC bits. §3 explains why none are needed under the ownership discipline.

Mapping to con-leche (the Expr side channel). For every new type `T`, the emitter emits what Lean elaborates, and the bridge needs per-constructor and per-case facts:

| construct | emitted Expr (as Lean's elaborator) | bridge fact needed | prelude constants |
|---|---|---|---|
| `S.mk a b` | `S.mk` app | encoding `encV (.s vs) = S.mk (encV …)` | the inductive `S`, `S.mk`, `S.rec`/`S.casesOn` |
| `match s with ⟨a,b⟩ => e` / `let ⟨a,b⟩ := s` | `S.casesOn motive s (λ a b. e)` | stored iota `S.casesOn m (S.mk a b) k = k a b`, the same shape as `pcases_mk` | as above |
| `s.f` | Lean elaborates `S.f s`; `S.f`'s body is a `.proj` | either con-leche `.proj` support, or the emitter rewrites `s.f` to `S.casesOn` (sound: the same denotation) | `S.f` |
| `none` / `some x` | `Option.none` / `Option.some` | `encV` for options | `Option`, `Option.none`, `Option.some`, `Option.casesOn` |
| `match o with \| none => a \| some x => b` | `Option.casesOn` | two stored iota equations | — |

Where the inductive declarations come from:
- `Option` is a core inductive, so it goes into the fixed prelude (tinyg grows by a few constants; to be probed like A3/A4).
- User structures are part of the program, so the emitted stream must carry `inductive` declarations. Today it carries only `def`s, and the bridge's `IndStored` is a hypothesis over List/UInt8/UInt64. This is the largest new bridge piece.
- Risk: user inductives and `casesOn` are listed as con-leche's first Kernel-tier gap (CONLECHE_KERNEL_GAP.md:37, 90). They may need con-leche support work, or a first stage limited to core types (`Option`) and pair-encoded structures.

## 3. Allocation and freeing

What we need to fix is a fixed κ and 16 MiB reserved per `bnew`, never reused. Options, with proof cost:

| option | runtime | what the proofs must add | cost |
|---|---|---|---|
| (a) region / arena per call | callee allocations are freed at return, except escaping ones | region stack in the heap model; escape analysis or copy-out of returned buffers; every call lemma changes | medium-large; escaping buffers (nano returns buffers a lot) make it awkward |
| (b) ownership-driven free | free a buffer at its last use (consumed without transfer); in-place update stays | `o41`/`OwnSpec` already know the death points; add a `drop` node and prove `Linear` ⇒ a dropped block is unreachable | small on the ownership side; needs an allocator that can free, so (b) goes with (d) |
| (c) reference counting (Lean-style) | inc/dec on copies, reuse when rc = 1 | an RC invariant on every heap op, every template, every Run lemma | large, and it buys sharing, which the linear discipline does not allow anyway |
| (d) an allocator written in nano, compiled into every binary | size-class free lists over the work block; growable buffers via allocate-copy-free | functional correctness of the allocator against `AllocSpec` (already in Spec/Alloc.lean:42-44, no Spec change); the `memoryNeeded` events (`MemEvent`) must reflect frees | medium; it is a nano program, so it is self-hosted and proved like any other (Sem + back end) |

Recommendation: (b) + (d).
- Ownership-driven `drop` with a verified size-class allocator written in nano.
- Per-buffer capacity: a buffer starts small and doubles by copy when full. This replaces the single κ and makes `NoCap` a memory question only.
- No RC: the linear discipline already guarantees the uniqueness RC would check at run time.
- Regions stay a possible later optimisation for call-local scratch.

## 4. Proof-gated memory (the owner's idea)

Goal: a user supplies a low-level implementation `f_impl` of a pure function `f` (in-place, manual buffers, unboxed), together with a proof. The compiler uses `f_impl` only with that proof, and the end-to-end invariant still holds: the compiled code computes exactly con-leche's denotation of the pure `f`. The proof is a refinement, never a trusted escape hatch.

### Statement

Keep three layers, each already proved for nano programs:

    machine run  ──(back end, existing)──►  Sem(f_impl)   [word-level semantics, Main/Sem.lean]
    Sem(f_impl)  ──(USER proof: refinement)──►  Ev(f)       [nano's big-step semantics of the pure def]
    Ev(f)        ──(bridge, existing)──►  Denotes(f)        [con-leche]

The low-level language is nano's own word-level subset: buffers, in-place `bset`/`bpush`, unboxed slots, still ownership-checked. So `f_impl` is an ordinary nano def that the back end already compiles and proves. The new obligation is the user's refinement lemma, for each gated pair `(f, f_impl)`:

    ∀ x, Sem κ f_impl (enc x) = .ok (enc (f x))      -- or Ev-level: Ev f_impl ↔ Ev f, on encoded values

### Who checks it

| option | how | trusted base | expressiveness |
|---|---|---|---|
| K: Lean kernel, when the per-program theorem is built | the refinement is a Lean theorem in the user's file. The joint theorem gets a premise `Refines o` (every gated pair has its lemma), discharged in Lean when instantiating `nano_theorem` for that program. Without the proof there is no theorem. The compiler emits the code, but the build target that states correctness fails | Lean kernel + leanchecker (unchanged) | anything Lean can prove |
| C: nano checks a certificate | nano itself checks a proof object (bisimulation table, normal-form certificate) before accepting | a verified checker inside nano (new, large) | only decidable fragments |

Recommendation: K. "The compiler accepts it only with that proof" then means the gate is at the theorem: the build that produces the correctness statement for the binary requires the lemma.
- No new trusted checker.
- Self-hosting is untouched: nano never runs the Lean kernel.
- C is useful only for narrow automatic classes, and nano already has one: `o41` is effectively an automatically checked certificate for in-place buffer updates.

### Relation to Lean

- `implemented_by` swaps in an unchecked implementation: it is a trusted escape hatch. That is exactly what this design must not be.
- `@[csimp]` is the closest analogue: the compiler replaces `f` by `g` only given a theorem `f = g`. Proposal K is csimp-style, but against nano's verified semantics, and covered end to end by the compiler's correctness theorem.
- FBIP and Lean's destructive updates (reset/reuse when RC = 1) are runtime optimisations justified on paper, not by a mechanised proof. nano gets the same effect statically from the ownership discipline (§3), so it needs no RC.

## 5. Aggressive optimisation for pure functions

- Unboxing: automatic for every non-recursive shape (§2). Structures, Option and small sums never allocate.
- No RC (§3): ownership is static.
- In-place reuse: already present for buffers (`o41`). It extends to arrays of arrays via take/put, the `Array.modify` / swap pattern: the outer buffer gives up an inner buffer, it is updated in place, then put back. That needs nested ownership in `OwnSpec` (a kind for "owned element").
- Cell reuse: with (b)+(d), a dropped block of the same size class is reused at the next allocation (allocator-level FBIP).
- Later: stack allocation of non-escaping small buffers, and register allocation of unboxed slots, which today live in frame slots.

## 6. Bounds

Today:
- input ≤ 2^20 bytes (Spec, `inputSmall`);
- work memory by premise (`memoryNeeded ≤ workLength`, Spec);
- output by premise (`≤ outputLength`, Spec) and by `NoCap` (κC = 2^21 words, an implementation premise in the joint theorem, not Spec).

| option | change | Spec change? |
|---|---|---|
| (i) per-buffer growable capacity (§3) | `NoCap` becomes implied by enough work memory and disappears as a premise | no (an implementation premise goes away) |
| (ii) raise `inputSmall` (e.g. to 2^32) | the loader/start code must handle larger inputs | yes (owner) |
| (iii) streaming input/output | the input/output blocks become streams with read/write steps | yes, a large one; not recommended now |
| (iv) bounds as explicit parameters (ROADMAP.md:105) | a size argument per call | yes |

DEPFREE's needs. DEPFREE is the prelude checker in nano's subset, on branch keep_round1_depfree, Testing/notes/DEPFREE.md. Its R3 is this decision.
- Ladder L1 checks the prelude: tinyg is 8.0 MB, 8× the 2^20 input bound (DEPFREE.md §2 M0, §4).
- L3 checks the full final-theorem exports: 777 MB and 14 M lines, about 740× over the bound (DEPFREE.md §7, "What L2/L3 need" 2).
- Carrying state between chunked runs is not viable at L3: the state is the whole environment, several GB.
- A proven compact encoder gains perhaps 3–5×, not 740×.
- Memory at L3: con-leche peaks at 1.58 GiB, while the ARM RAM window is 1 GiB. DEPFREE's plan is compact arenas plus reclamation at declaration boundaries (DEPFREE.md §7, 3), which is exactly §3's ownership `drop` + allocator (an arena dropped at each declaration).

Recommendation, by stage:
- (i) now, for nano's own programs.
- For DEPFREE L1 (8 MB): (ii), raising `inputSmall` to 2^24 or 2^26. This is a small Spec change. Chunking would need a glue lemma; a compact encoding alone does not get to 1 MiB.
- For L2/L3 (777 MB): (iii) streaming input. A larger fixed bound also needs a correspondingly larger proven RAM window, because the input block must sit in it. So streaming, a read-next-block step in the Spec machine interface, is the only route that scales. It is a larger Spec change, best designed once and then used by L1 as well.

## 7. Staging (rough estimates for one engineer, including self-host regeneration and gates)

1. **S1: unboxed Option + user structures, no heap (2–3 weeks).**
   - Parser/emitter for `S.mk`, `match`, `none`/`some`, `Option.casesOn`; projections via casesOn.
   - Codegen generalises the pair-slot templates.
   - Ev/Sem cases.
   - Bridge: `encV`, typing, casesOn iota.
   - Prelude: `Option`, plus a probe.
   - Open risk: user inductive declarations in the stream (§2). Fallback: core `Option` + `Prod`-encoded structures first.
2. **S2: growable buffers + verified allocator + ownership `drop` (3–4 weeks).** Removes κ and `NoCap`; fixes "64 DP rows". Spec untouched.
3. **S3: non-recursive sum types, tag + union (1–2 weeks).**
4. **S4: arrays of arrays, nested ownership take/put (2 weeks).**
5. **S5: proof-gated implementations, option K (2–3 weeks).** A `Refines` premise in the joint theorem; a worked example (in-place sort refining a pure sort).
6. **S6: recursive inductives on the heap (4+ weeks).** Only once S2's allocator exists.

## 8. Decisions for the owner

1. **Layout of non-recursive A7 shapes.**
   - Options: (a) unboxed slots (structures, Option, small sums), box only above a width cap; (b) box everything with a header (simple, slow, heap-heavy).
   - Recommend (a), with cap W = 8 slots.
2. **Where structure/inductive declarations come from.**
   - Options: (a) the program's own stream carries `inductive` declarations (general; needs con-leche/bridge inductive support); (b) only core types (`Option`) in the fixed prelude, and user structures encoded as nested pairs; (c) (b) first, then (a).
   - Recommend (c).
3. **Projections.**
   - Options: (a) emit `S.f s` and add `.proj` support to the bridge (and con-leche if needed); (b) the emitter rewrites `s.f` to `S.casesOn`.
   - Recommend (b) for S1: the same denotation, and no `.proj` work.
4. **Freeing.**
   - Options: (a) regions per call; (b) ownership `drop` + verified nano allocator; (c) reference counting; (d) keep never-free, only shrink κ.
   - Recommend (b).
5. **Buffer capacity.**
   - Options: (a) per-buffer growable (allocate, copy, free); (b) a smaller fixed κ per buffer type; (c) keep the global κ.
   - Recommend (a). It removes the `NoCap` premise from the joint theorem.
6. **Proof-gated memory: who checks.**
   - Options: (K) the Lean kernel, via a `Refines` premise on the per-program theorem; (C) a certificate checker inside nano.
   - Recommend K. Also confirm: no `implemented_by`-style unchecked path ever.
7. **Proof-gated memory: the low-level language.**
   - Options: (a) nano's existing word-level subset (`Sem`), still ownership-checked; (b) a new lower-level language (raw loads/stores) with its own semantics and back-end proof.
   - Recommend (a). Revisit (b) only if a real use case needs unchecked aliasing.
8. **RC.**
   - Options: (a) never, sharing is forbidden by ownership; (b) add later for persistent/shared data.
   - Recommend (a) for now.
9. **Input bound (DEPFREE R3).**
   - Options: (a) keep `inputSmall ≤ 2^20` (DEPFREE stays blocked at L1); (b) raise it to 2^24–2^26, a small Spec change that unblocks L1 (8 MB) but not L3 (777 MB, over the 1 GiB ARM RAM window); (c) a streaming input interface in Spec, the only route to L3, a larger Spec change; (d) (b) now for L1, (c) designed before L2.
   - Recommend (d). Memory for L3 additionally needs decision 4's `drop` + allocator: reclamation at declaration boundaries, as in DEPFREE.md §7.
10. **Stage order.**
    - Options: S1 → S2 → S3 → S4 → S5 → S6 (as §7), or S2 first, which fixes the memory blow-up before adding shapes.
    - Recommend S2 first if current users hit the 16 MiB-per-`bnew` limit (BACKEND_GROWTH.md:10 says they do); otherwise S1 first.
