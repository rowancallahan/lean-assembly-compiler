# BACKEND_GROWTH: what a tiny alignment kernel needs from the back end (branch keep_round1_backend-align)

## 1. The kernel in TODAY's subset: it works
`Testing/nano/align/`: three DP kernels, input `la, a[la], b[rest]`, output 8 bytes LE.
| file | computes | layout |
|---|---|---|
| `ed.lean` | Levenshtein distance | one Buf, two rows by parity, `bset` in place |
| `nw.lean` | Needleman–Wunsch global score (+2/−1/−2) | same, Int as two's complement UInt64 |
| `sw.lean` | Smith–Waterman local score, clamped at 0 | same, best cell carried as a pair result |
| `*_rows.lean` | the same with one `bnew` per DP row | fails at ~64 rows (see A1) |

Checked: `run.sh` compiles each with `B2.bin` on QEMU RISC-V and compares with `semrun` (reference semantics) and
`ref.py` (Python). Results: 36/36 small cases agree; 40 random inputs × 3 kernels (`lb` ≤ 3000, alphabets AC/ACGT/all
bytes) agree. Speed: SW at 255 × 30000 cells = 1.8 s under QEMU.
Not checked: ARM, the Sail models, any proof about the kernels beyond the compiler's own theorem.

What was awkward or failed, in the order I hit it:
1. A def that returns the output `List UInt8` must take the input `x` first, even if unused (`def g (x) (v) (o)`); without
   it PARSE REJECT. No diagnostic from B2 (empty code); only `semrun` names the stage.
2. `^^^` is rejected by the lexer (no `^` token), although `Sem.binop` has op 8 and the codegen/back ends emit `xor`.
   Workaround: the signed compare uses `a + 2^63 < b + 2^63` (adding 2^63 = flipping the top bit).
3. Signed Int: none. Two's complement on UInt64 works for `+ - *`; `max`/`min` need the bias trick above (2 extra adds
   per compare) and a zero-arity def `h := 9223372036854775808`. Negation is `0 - x` (`-x` rejected).
4. Buffers: each `bnew` reserves 2^21 words (16 MiB) from a bump heap that is never freed (`g_999`, Gen.lean:34;
   `g32` p=5, Gen.lean:145). With the 1 GiB work block that is ≤ ~63 `bnew` per run. One Buf per DP row runs out of
   work memory (status −1) at 64 rows. Workaround: one Buf, manual row offsets, `bset` in place.
5. Silent wrong answers: `bget` out of range returns 0, `bset` out of range is a no-op, and fuel exhaustion returns the
   zero arm. All three are Lean's semantics, so the compiled code is right by the theorem, but a fuel mistake in my
   init loop (`i0` needs 2(lb+1) steps, fuel `len' x` gave fewer) produced wrong scores with no error.
6. Fuel: every loop needs a Nat fuel argument; the only fuel source is `len' x` or a numeral. Loops longer than the
   input (row init of 2 rows) need two calls.
7. No 2D arrays, no structures, no Option: offsets `(i &&& 1) * (e + 1) + j` and pairs were enough here.
8. Not needed by these kernels but by the real lean-align ones (see assess/leanalign-1/2): `/` and `%`, UInt32/UInt8
   arithmetic, Option/structures, arrays of arrays, typeclass-generic code.

## 2. Lists
### (a) Back-end features, with cost through the chain
Chain stages: Sem (`Nano/Main/Sem.lean`) → Ev/emitXs (`Nano/Expr/*`) → Close/FullOk slices (`bridge/Bridge/Close/*`) →
codegen (`Gen.lean` = `self_S` g-functions) → RV/ARM (`Nano/Base/Riscv/Steps`, `Nano/Run/A64*`) → self-host
(regenerate `self_S`, B1/B2/B3 fixed point, DDC). A one-op change touches ~20 files (helper trace; sizes estimated).
| # | feature | why (kernel) | Sem | Ev/emitXs | Close | codegen | RV / ARM | self-host | estimate |
|---|---|---|---|---|---|---|---|---|---|
| A1 | buffer reuse / smaller or per-call capacity | per-row Bufs, temporaries | memory model (`push`/`.cap`, `NoCap`) | Buf invariants | slice for new prim | heap layout | none new | regenerate | large (memory model) |
| A2 | signed compare (cmp 3, `blt` / ARM LT) | max/min of scores | `ite` case 3 | `EvB` case | cmp case split | `g36` bound, IF funct3 4 | RV `blt` step; ARM `condV` LT/GE | regenerate | medium (≈ increment 2: 1–2 days) |
| A3 | xor on the proof side (op 8) | bias trick, hashing | done | `binV`/`binX`/`bin_case` | op case split | done | done | none | small |
| A4 | `/`, `%` (UInt64, x/0 = 0) | decimal output, banding | binop 9/10 | Ev cases | case split | `divu`/`remu` + zero guard (RV divu/0 = −1) | RV M-ext steps; ARM `udiv`/`msub` | regenerate | medium |
| A5 | checked `bget`/`bset` (fail on out-of-range) | fail-fast | needs a Lean-level def that is not `getD` | | | | | | needs owner: changes the subset's meaning |
| A6 | Int64 as a type (signed `<`, `/`, `>>>` arithmetic) | Int scores | new value type | width/shape | new kinds | sign ops | `sra`, `div` | big | large |
| A7 | structures / Option / arrays of arrays | lean-align mapper | new shapes | R/ArgsR | slices | layout | — | big | large |

### (b) Front-end features (for later)
- lexer token `^^^` (with A3); unary `-x`; hex literals; comments in the compiler input;
- output helpers without the dummy `x` parameter; diagnostics naming the rejected construct (B2 is silent);
- identifiers longer than one letter + digits; `for`/`while` sugar desugaring to fuel loops with computed fuel;
- `Int64` surface (`a.toInt64 < b.toInt64`) for A2/A6; `structure` and pattern `let` beyond pairs.

### (c) Cross-cutting: prelude growth (owner decision)
The Close/Denotes bridge checks every Lean constant a program's Expr uses against the con-leche prelude
(`closePre tinyg`, `Testing/denotes_real/tinyg.ndjson`, 2837 constants, `check_prelude.sh`). Any feature with a new Lean
surface adds constants there, so it needs a re-export of tinyg, `PreludeOk` re-checked by con-leche, Denotes facts for the
new constants, and a bridge lemma. Candidates can be batched into ONE prelude extension + one con-leche rerun (as
`bool_sep` was, SEPARATION.md). Constants each feature would add (none is in tinyg today; checked by grep):
| feature | Lean constants to add (with their instances / defs) |
|---|---|
| A2 signed compare with a surface | `Int64`, `UInt64.toInt64`, `Int64.lt` / `instLTInt64`, `Int64.decLt`, `BitVec.slt` (or a prelude def `slt` over them) |
| A3 xor | `HXor.hXor`, `instHXor`, `UInt64.xor`, `instXorUInt64`, `BitVec.xor` |
| A4 `/` `%` | `HDiv.hDiv`, `HMod.hMod`, `UInt64.div`, `UInt64.mod`, their instances, `BitVec.udiv`/`umod` |
| A6 Int64 type | A2's set + `Int64.add/sub/mul/neg/div`, `Int64.ofInt`/`toInt`, `BitVec.sdiv`/`sshiftRight` |
| A7 Option / structures | `Option`, `Option.none/some/casesOn`, `Prod`-like user structures and their `casesOn`/projections |
A2 is therefore done as A2' (below) for now; A3 and the rest wait for the prelude decision.
A1 (buffer reuse, 16 MiB per `bnew`) and the silent out-of-range `bget`/`bset` / fuel-exhaustion behaviour (§1 items 4-5)
are for the owner's bounds/memory decision; the memory model is not changed on this branch.

## 3. Proposal for step 3 (needs the coordinator's pick)
Nothing in the kernel is blocked today. The two smallest back-end features that improve it:
- **A2 signed compare (recommended).** One new condition code through Sem → Ev → Close → codegen → RV `blt`/ARM LT.
  Surface: through the Lean-elaborator Expr entry (`a.toInt64 < b.toInt64` in Lean) first, nano's parser later. It
  removes the bias trick from every max/min in nw/sw.
- **A3 xor on the proof side.** Smaller, but it only removes a two-add workaround, and it needs the lexer change to
  be visible in nano source (front end).
A1 (buffer reuse) is the one that actually bit the kernel (per-row Bufs fail), but it is a memory-model change, not a
small step.

## 4. Decision (coordinator, 2026-12-01): A2' = codegen recognises the biased compare
Keep `a + h < b + h` (h = 2^63, Lean-valid, in tinyg) as the signed compare; Gen emits one signed branch (RV `blt`,
ARM `cmp` + `b.lt`) for `ite 2 (bin 1 a (const h)) (bin 1 b (const h))` instead of two adds + `bltu`. Statements unchanged.
