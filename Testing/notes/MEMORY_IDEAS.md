# Ideas for memory (from the owner's questions, 2026-12-28)

**Ideas only. Nothing here is decided or built; the owner picks later.** The older, longer design is `Testing/notes/MEMORY_DESIGN.md` on branch `keep_round1_memory-design` (2026-12-02, from before structures and
enums; bring it up to date first). To be settled in one sitting with `MUST_FIX_TYPE_ENCODING.md`: how a list lies in memory is part of the same question.

**Why it is needed:** lists are freed and grow since 2026-12-30 (GROWING_LISTS.md), but only lists of numbers. Lists of anything but bytes, trees, nested arrays and probably numbers over 64 bits wait for this.

## The owner's question first
Which programs should nano run: mostly bytes and numbers, or also tree-heavy code (compilers, proof checkers)? Trees whose versions share parts are the reason to design for reference counts from the start.

## Ideas

1. **Borrow checker.** nano has a small one: one owner, others may only read (`OwnSpec`, proved). Next: several readers at once, as long as nobody changes or frees the list. Two approved rule changes are in `OWN_BORROW.md` (`keep_round1_attack`).
2. **Copy where a program needs two owners.** The value stays Lean's; it costs time and memory. nano should report where it copies.
3. **Freeing: an unproved step guesses, a proved checker confirms.** The guess says where each list is freed; the checker shows that nobody uses it afterwards. A wrong guess refuses a program, it never gives a wrong answer. The ownership stage works like this today.
4. **A small proved allocator, lists that grow** (start small, double when full). Proved, not checked at run time: a run-time check costs speed and may stop a program midway. It has to meet `Spec/Alloc.lean`, which fixes no method. The "never hits the capacity"
   premise could then leave the headline: its wording is the owner's.
5. **Reference counts.** Slower in ordinary code (a counter to update, a check before a change in place), much faster when large values are shared; no program refused for sharing. Many more proofs: every step that touches memory. Lean counts too, and skips the counter for values that are only read.
   Possible later, helped by 1, which says where the counter can be skipped. To keep the door open: an unused word in each block (8 bytes).
6. **Low-level code with neither, given a proof.** The proof shows that the code touches only its own memory and what it may read, and that it gives the same result as a plain Lean definition. No proof: refused; never trusted unchecked. Who checks:
   * Lean, as a premise of the program's correctness theorem. Anything can be proved; nano alone cannot tell, so it refuses by default, and a build that allows it says "proof not checked here";
   * nano, for a small certificate ("these two do not overlap", "this index is in range") with a proved checker. Keeps nano standalone, for the facts it knows;
   * a full proof checker in nano: too large, and con-agua (Lean FRO) is one. Use theirs, don't build one.
   * Model: kim-em/asm_extern (Apache-2.0, cite it): its way to state "this assembly implements this Lean function". On 2026-12-26: x86-64 Linux only, small routines without calls, numbers and read-only arrays or strings in, no new lists out.

**Suggested order (coordinator, not decided):** 1, 2, 3 with 4, then 6; 5 only if programs copy too much.

## Smaller questions
* Input size: 1 MB today (`Spec`). 16 to 64 MB is a small change of `Spec`, reading in pieces a large one.
* Lists of structures: items side by side; addresses only for types that contain themselves.
* `Option` and enums with fields: are unused words 0 as part of the encoding, or only inside nano (`OPTION_DESIGN.md`, `keep_round1_option`)?
