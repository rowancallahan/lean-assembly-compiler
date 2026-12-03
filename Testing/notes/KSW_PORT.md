# KSW_PORT: lean-align's banded affine kernel in the nano subset (branch keep_round1_ksw, 2026-12-03)

Files: `Testing/nano/align/ksw/{ksw.lean, KswPort.lean, KswTodo.lean, ksw_run.sh}`. Nothing in Spec/, Nano/, bridge/, Main/
or any lake target changed. lean-align at commit `624064e` (toolchain v4.35.0; this repo rc3; the Lean files here are
elaborated inside the lean-align checkout, not by this repo's lake).

## 1. Which function (a)
lean-align has no file named ksw. Two banded affine kernels exist:

| candidate | where | proved? |
|---|---|---|
| `TierHeur.bandDP` / `bandCellsG` (semi-global, CIGAR, UInt32 cells) | `Aligner/mapper/TierHeur.lean:598`, `:389` | NO spec theorem. `Proofs/Report.lean:7` calls it "a fast unproved aligner"; its output is re-checked by `chkCand`. Only `bandDPg_jump` (two variants equal, `BandCellsJProof.lean:255`). |
| **`MapSpec.bandEnd`** (score only, Gotoh 3 states, band 2B+1, capped at T) | `Aligner/kernels/mapper_band/MapperBandKernel.lean:190` (`cellVals :147`, `bandRow :160`, `bandRows :177`) | YES: `bandEnd_spec`, `MapperBandProof.lean:254`, axioms propext/Classical.choice/Quot.sound. |

Ported: `bandEnd`. Statement of the spec theorem (verbatim):
```lean
theorem bandEnd_spec (sc : Scoring) (hv : ValidScoring sc) (T : Int) (B : Nat) (hb : BandOK sc T B)
    (xs gs : List Char) (e : Nat) (he : e ≤ gs.length) (rb gb : ByteArray) (hr : Encodes rb xs)
    (hg : Encodes gb gs) :
    match bandEnd sc T B rb gb e with
    | some A => A.size = 2 * B + 1 ∧ ∀ k, k < 2 * B + 1 → Valid xs.length B e 0 k →
        Rel T A[k]! (cv sc xs gs e none 0 (pOf xs.length B e 0 k))
    | none => DeadRow sc T xs gs e 0
```
`cv … 0 p` = the specification's optimal affine score (`sv` = score part of `bellmanAux`) of the whole read against
genome letters `[p, e)`; `Rel T c v` = equal when either is ≥ T. Entry k is the window of length n + k − B ending at e.
So this is the "extension to a fixed end, all starts in the band" kernel, not a ksw_extz clone (no z-drop, no CIGAR).

## 2. The port (b)
`ksw.lean`, 6 defs + `m`, 30 lines. Fixed parameters: scoring (0, −4, −6, −2), T = −12, B = 3 (`bandOf_default`),
e = |b| (the window ends at the end of the segment).
- Input (as ed/nw/sw): byte 0 = la, read a (la bytes), genome segment b (rest). la ≤ 255.
- Output: `none` → one word 0; `some A` → word 1, then A[0..6]; words 8 bytes LE, Int as two's complement.
  (Differs from the single 8-byte result of ed/nw/sw: the function returns 7 scores or none.)
- Layout: one Buf of 21 words = rows N, X, Y, updated in place exactly as `bandRow` does (stale cells included).
- Int: UInt64 two's complement; `max` and `T ≤ v` by the 2^63 bias compare. No `/ % ^^^`, no non-tail recursion needed.
- Subfolder `ksw/` (not `align/ksw.lean`): `align/run.sh` globs `align/*.lean` and asks `ref.py` for the expected value;
  ref.py has no ksw entry and I may not edit it. `ksw_run.sh` follows the run.sh flow with lean-align as the reference.

Checks, all passing (`LEANALIGN=<checkout> Testing/nano/align/ksw/ksw_run.sh`, ~10 s):
1. the port text inside KswPort.lean = ksw.lean (diff);
2. Lean `#eval`: `m x = ref x` on 3006 inputs (6 fixed + 3000 pseudo-random: la < 40 or < 256, alphabets AC / ACGT / all
   bytes, segment = unrelated / equal / prefix added / deletion / insertion / mismatch); 2688 give `some`;
3. RISC-V: ksw.lean compiled by `B2.bin` under qemu-riscv64 (8372 bytes of code), 60 of those inputs run under
   qemu, output = the Lean reference, exit 0.

Mismatches found: none.
NOT checked: `semrun` (needs this repo's `Nano.Main.Sem` built; not built in this session), ARM, large inputs
(> 255-letter reads are impossible by the la byte; long segments only cost input size), other scorings/T/B.

## 3. Proof state (c)
Goal: `m_eq_ref : x.length < 2^32 → m x = ref x`, `ref` = `bandEnd sc0 (-12) 3 rb gb gb.size` behind the byte convention.
Then `bandEnd_spec` transfers to the port, and nano's theorem to the machine code.

Proved (KswPort.lean, no sorry, elaborates in lean-align):
- `slt_bias`, `lt_enc`: the 2^63-bias compare is the signed compare; on encoded Ints in ±2^62 it is `<` on Int.
- `x2_enc` (= Int `max`), `sl_enc`, `enc_add`, `enc_sub`, `toInt_enc`.
- `i0_init`: the 21-word initial Buf = 21 × enc (−13). `g8`: `g 8` appends the 8 LE bytes.
- **`cellP_enc`**: the three values the port writes for a cell = `cellVals sc0` of lean-align on encoded inputs, for
  all 4 border cases, and entries in [−L, 0] stay in [−(L+8), 0]. This is the arithmetic core.

Open (KswTodo.lean, 4 sorry, statements type-checked):
- T1 `rw_sim`: `rw` = `bandRow` under `Rep` (Buf = map enc (N ++ X ++ Y)).
- T2 `rs_sim`: `rs` = `bandRows`. T3 `o7_out`. T4 `m_eq_ref`.

## 4. Remaining plan and estimate (d)
| step | work | est. |
|---|---|---|
| T1 | induction on fuel; unfold `bandRow` (WF, has an equation lemma); index facts UInt64.ofNat ↔ Nat (`e+i+3 < n+k`, `p`, `k == 0`, `k+1 < 7`; all < 2^33); `rd` = `rb.get!` / `gb.get!` from `Inp`; `bget`/`bset` on `map enc (N++X++Y)` = `N[k]!`/`set!`; then `cellP_enc`; alive flag by `sl_enc` | 1–1.5 days |
| T2 | induction on fuel, uses T1 with k = 0, f = 8; range L + 56 per row, ≤ 13 + 56·256 < 2^59 | 0.5 day |
| T3 | 7 unfoldings + `g8` | 1 hour |
| T4 | `rd x 0`, `len`, the guard, `i0_init`, T2 at i = n with fuel |x| ≥ n + 1, T3 | 0.5 day |
Total ≈ 2.5–3 days of Lean work. Risk: low (no new idea needed; the only non-mechanical part, the cell arithmetic and
the range invariant, is done). Largest cost: UInt64/Nat index bookkeeping in T1.

After that, to state the result about machine code: instantiate nano's headline theorem at ksw.lean's source bytes
(needs the source accepted by the proved front end; B2 accepts it, `semrun` not run here).

Limits of the port vs the real kernel: scoring, T, B, e are constants (parameters would be extra input words; `B`
variable needs the row loops on fuel 2B+1, straightforward); genome is a byte list, not the packed `PGen` (`GRead`).
