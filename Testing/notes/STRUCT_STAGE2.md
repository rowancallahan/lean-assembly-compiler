# Structures, stage 2: plan (no code yet)

**The size limit is the problem.** nano's own code may grow by 75 KB for structures (75,000 bytes); 61,056 are used (637,360 against 576,304 on wave1).
About 14 KB are left, and the parts below need about 27 KB. **The owner has to raise the limit, or choose.** I would take rows 1 to 3 now (about 13 KB).

All numbers here are estimates, from stage 1: 326 lines of rules, 540 of code, about 7,900 of proofs, 61 KB.

| | what | how | rules, lines | bytes | risk |
|---|---|---|---|---|---|
| 1 | `match p with \| ⟨a, b⟩ => …` | becomes `let (a, b) := p` in the `match` stage; needs the type of `p`, so it moves to the types stage | 25 | 5 KB | nested patterns: refuse at first |
| 2 | `(f a).x`, `p.1` | `p.1`: the number is a field index. `(f a).x`: one def per used field, `def P.x (p : P) : …`, called as `P.x (f a)`. A `let` does not work: the number rule refuses a block there | 25 | 5 KB | a def name with a dot must stay impossible for users |
| 3 | fields in any order | the values are pure, so only the text moves: remember where each value starts and copy at `}` | 20 | 3 KB | Lean's order of work could change which numbers become Nats: grid test with both orders |
| 4 | `Buf` and `List UInt8` fields | a field's type code gets the type; `wrap` stays for `UInt64` only. Then the ownership check decides | 15 | 4 KB | see below |
| 5 | `inductive C \| a \| b`, `match c with \| .a => …` | constructors become numbers; `match` must name every constructor or end with `_`; no `==`, no `deriving` | 45 | 10 KB | new kind of type: nominal, never a `UInt64`; Lean's order of names `.a`, `C.a` |

**Buffer fields** wait for `keep_round1_own` (CODE-SIZE-2, `OWN_PASS.md` there), which makes a def that passes a buffer on compile. Two facts from them:
`{ r with n := k }` then works; after `let v := r` the buffers of `r` are gone, although Lean accepts using them. That limit stays, and the error must say so.

**Order:** 1, 2, 3 on this branch after stage 1 is on green; 4 after `keep_round1_own`; 5 last and on its own branch, because it adds a new kind of type.

**Test first.** `Testing/nano/structnative/grid.py` gets one row per new form before its code is written. In stage 1 it found in minutes what 700 random programs had missed.
