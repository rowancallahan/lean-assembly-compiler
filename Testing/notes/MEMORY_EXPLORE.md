# MEMORY_EXPLORE: worked examples for MEMORY_DESIGN.md (exploratory, NOT for merging)
Branch `keep_round1_memory-explore` from green (`keep_round1_final-green` @ 801bcd8b), 2026-12-03, HALT-2, one hour.
No owner decision implied. Design reference: `Testing/notes/MEMORY_DESIGN.md` on `keep_round1_memory-design`.
All nano programs are in `Testing/memory_explore/`, compiled by green's B2 (RISC-V, `qemu-riscv64` + `shim_rv`).

## 1. Unboxed Option / structure (S1)
- **Works today, by hand**: Option as an unboxed `(tag, payload)` pair. `option.lean`: `fg` (first byte > 100, as an
  index) returns `UInt64 × UInt64` = (1, i) / (0, 0); `m` branches on the tag. B2 accepts it. `abz` → `1 2`, `abc` → `0`.
  No heap; the pair is two slots, as MEMORY_DESIGN §2 says.
- **What Lean elaborates** (`#print`, pp.explicit, on a real `Option` / `structure` version):
  - `match o with | none => 0 | some v => v + 1` becomes `useO.match_1 (motive) o (fun _ => 0) (fun v => v + 1)`.
    **Surprise**: an auxiliary MATCHER def (`useO.match_1`, defined via `Option.casesOn`), not `Option.casesOn`
    inline. The emitter must either emit the matcher def too (as Lean does) or inline its `casesOn` body. The latter
    yields the same denotation but a different constant set than Lean's elaboration, which matters for
    `C_lean_all`-style "same as Lean" checks.
  - `p.a` on `structure P where a b : UInt64` becomes `P.a p`, and `P.a := fun self => self.1`: a `.proj`, which
    con-leche's scope check rejects today (MEMORY_DESIGN §1). So structures need `.proj` support, or the emitter rewrites
    projections to `P.casesOn` (MEMORY_DESIGN §2's option).
- **Not done**: the con-leche prelude probe for `Option` (no time). Next: add `Option`/`Option.casesOn` to a copy of
  the tinyg prelude export and run `check_prelude.sh` (REEXPORT=1) as for A3/A4.

## 2. S2 allocator written in nano
- `alloc.lean`: a size-class allocator over ONE `Buf` arena. Layout:
  - `h[0..7]`: the free-list heads for classes 0..7 (block payload `2 << c` words: 2..256);
  - `h[8]`: reserved;
  - a block at address a: `h[a]` = class (header), `h[a+1 ..]` = payload; a free block's `h[a+1]` = next free.
  `alloc h c` pops the class list or bumps (`bpush` header + zero payload); `afree h a` pushes onto its list. About 30
  lines of nano. B2 and the ownership stage (`o41`) accept it unchanged: the arena is threaded linearly through
  `Buf × UInt64` results.
- Tests (qemu, RV), checked by hand:
  - input (1,2): `9 14 19 9 19 28 33`. Class 1 is 5 words (9, 14); class 2 starts at 19. After freeing 9 and 19,
    `alloc` reuses 9 and 19; the next block goes at 28; the arena is 33 words.
  - input (0,0): LIFO reuse (15, then 9).
  - input (7,7): the 256-word class (output bytes are mod 256).
- `rows.lean`, the motivating case (today one `bnew` per DP row fails at about 64 rows): 1000 rows, each `alloc`ed
  (class 3, 16 words), filled from the previous row, then the previous row is freed. The arena stays **43 words**
  (2 live blocks + 9), and the last value 501500 mod 65536 = 42748 matches.
- **Surprises / limits**:
  - a shift amount must be a literal (`2 <<< c` is rejected), so the class size is a table;
  - `bnew` takes no argument;
  - a fuel loop carrying a `Buf` and the output `List UInt8` together is rejected (both orders, and returning both);
    a `Buf`-only loop is fine. Output therefore goes in `m`.
  - Inside one arena, "addresses" are word indices into the arena Buf: the allocator is an ordinary nano program over
    the existing semantics. No new runtime primitive is needed for S2 in this form.
- **Spec sketch against AllocSpec** (Spec/Alloc.lean, no change): an abstraction `blocks h : List (addr × class)` (live)
  and `free h : List addr`. Invariant: the free lists and live blocks partition `[9, bsize h)` into class-sized
  blocks; `alloc` returns a block disjoint from all live ones, of payload ≥ the request; `afree` of a live block keeps
  the invariant. That is AllocSpec's "block inside work, apart from blocks in use" with work = the arena. The proof is a
  nano-program proof at the Sem level (like C's own defs), not a back-end change. Open: the real S2 also needs `drop`
  points from `o41` to call `afree`, and buffers as arena blocks (BGET/BSET by offset), which changes every Buf-using
  program. This toy only shows the allocator itself.

## 3. Proof-gated memory, option K: a worked toy
- `Refine.lean` (Lean, builds against `Nano.Main.Prelude`; axioms `[propext, Quot.sound]`):
  - `addk`: an in-place nano loop `bset b i (bget b i + k)`;
  - `addk_inv`: the loop invariant (prefix mapped, suffix untouched) by induction on the fuel;
  - `addk_refines : addk (b.length + 1) b 0 k = b.map (· + k)` for `b.length < 2^63`;
  - the gate as a premise: `structure Refines impl spec : Prop`, `addk_gate : Refines (addk …) (List.map …)`.
- The same text is nano source: `addk.lean` (B2 compiles it; `abc\x01` + 3 → `100 101 102 4`). So the refinement is
  about the very def the back end compiles. That is option K's point: no translation between the "impl" the user
  proves and the code that runs.
- About 40 lines of proof for a map loop. List lemmas (`getElem_set`, take/drop) carry it; UInt64 ↔ Nat index casts
  cost about half. Next: state `Refines` at the Sem level (`Sem κ impl (enc x) = .ok (enc (spec x))`) and derive it from
  this Lean-level equation via nano's existing `Sem = Lean value` link for accepted programs (the `C_lean_all`-style
  results), instead of re-proving per program.

## Summary
- **Works**:
  - unboxed Option as a pair by hand;
  - a size-class allocator written in nano, which bounds memory for the 1000-row case;
  - a Lean refinement proof about the very nano def.
- **Doesn't (yet)**:
  - Lean's `match` uses auxiliary matchers, and structure fields are `.proj`: both are emitter / con-leche work;
  - nano's Buf + output-list loop restriction;
  - the allocator is not yet integrated: no `drop` and no Buf-as-block.
- **Not attempted**: the con-leche prelude probe for `Option`.
