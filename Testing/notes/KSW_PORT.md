# KSW_PORT: lean-align's banded affine kernel in the nano subset (branch keep_round1_ksw, 2026-12-03)

Files: `Testing/nano/align/ksw/{ksw.lean, KswPort.lean, ksw_run.sh}`. Nothing in Spec/, Nano/, bridge/, Main/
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
`ksw.lean`, 7 defs + `m`, 37 lines. Fixed parameters: scoring (0, −4, −6, −2), T = −12, B = 3 (`bandOf_default`),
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
2. Lean `#eval` (now redundant with the proof `m_eq_ref`, kept as a smoke test and as the source of the RISC-V cases):
   `m x = ref x` on 3006 inputs (6 fixed + 3000 pseudo-random: la < 40 or < 256, alphabets AC / ACGT / all
   bytes, segment = unrelated / equal / prefix added / deletion / insertion / mismatch); 2688 give `some`;
3. RISC-V: ksw.lean compiled by `B2.bin` under qemu-riscv64 (8372 bytes of code), 60 of those inputs run under
   qemu, output = the Lean reference, exit 0.

Mismatches found: none.
NOT checked: `semrun` (needs this repo's `Nano.Main.Sem` built; not built in this session), ARM, large inputs
(> 255-letter reads are impossible by the la byte; long segments only cost input size), other scorings/T/B.

## 3. Proof state (c): DONE, no sorry
```lean
theorem KswPort.m_eq_ref (x : List UInt8) (hx : x.length < 2 ^ 32) : m x = ref x
-- 'KswPort.m_eq_ref' depends on axioms: [propext, Classical.choice, Quot.sound]
```
`m` = the port (the PORT block of KswPort.lean, diffed against ksw.lean, over a copy of the 10-line nano prelude);
`ref x` = `[]` if |x| < la + 1, else `bandEnd sc0 (-12) 3 rb gb gb.size` with rb = bytes 1..la, gb = the rest,
`none` ↦ word 0, `some A` ↦ word 1 ++ the entries as two's complement words (`w8go`: low byte, then `>>> 8`, 8 times).
In range = any input shorter than 2^32 bytes (la < 256 holds by the format). No bound on the values is assumed:
the proof carries the invariant "every entry in [−L, 0]", L growing by 8 per cell (≤ 13 + 56·256), so the two's
complement arithmetic never wraps.

KswPort.lean, ~370 lines of proof, elaborated in ~10 s inside lean-align (`lake env lean`), not by this repo's lake:
- `lt_enc`, `x2_enc`, `sl_enc`, `enc_add`, `enc_sub`: the 2^63-bias compare = signed compare; `x2` = Int `max`.
- `cellP_enc`: the three values written for a cell = lean-align's `cellVals sc0` on encoded inputs, all 4 border cases,
  and the range step.
- `buf_get`, `buf_set`, `rep_take`: the 21-word Buf = `map enc (N ++ X ++ Y)` (`Rep`); by 7 cases on k.
- `rd_rb`, `rd_gb`: `rd` on the input = `rb.get!` / `gb.get!` (`Inp`).
- `rw_sim`: row loop `rw` = `bandRow` (induction on fuel). `rs_sim`: `rs` = `bandRows`. `o7_out`, `g8`: output.
- `m_eq_ref`: the assembly.
No `native_decide`, no `bv_decide` (a first version used `bv_decide` twice; it adds native axioms, replaced).

Also proved: `m_spec` = `bandEnd_spec` ∘ `m_eq_ref` (same axioms). For `Inp x rb gb`, `Encodes rb xs`, `Encodes gb gs`:
```lean
match bandEnd sc0 (-12) 3 rb gb gb.size with
| some A => m x = (w8 1 ++ A.toList.flatMap fun v => w8 (enc v)) ∧ A.size = 7 ∧
    ∀ k, k < 7 → Valid xs.length 3 gs.length 0 k →
      Rel (-12) A[k]! (cv sc0 xs gs gs.length none 0 (pOf xs.length 3 gs.length 0 k))
| none => m x = w8 0 ∧ DeadRow sc0 (-12) xs gs gs.length 0
```
i.e. the port's output words are the specification's optimal affine scores of the read against the windows ending
at the end of the segment, exact when ≥ −12.

Not proved here:
- machine code = `m`: instantiate nano's headline theorem at ksw.lean's source bytes. Needs (i) this repo built,
  (ii) `denotes`-style link between nano's semantics of the source and the Lean defs `KswPort.m` (the copy in
  KswPort.lean is over a re-declared prelude in another toolchain, v4.35.0 vs rc3; it must be restated in this repo
  or checked by con-leche). Not estimated here; it is the same step as for ed/nw/sw.

## 4. Caveats
- Two toolchains: KswPort.lean cannot be a lake target of this repo (imports lean-align, v4.35.0). It is checked by
  `ksw_run.sh` only. If it should be built here, lean-align's `MapperBandKernel`/`MapperBandSpec` closure (4 files +
  Spec/core deps) would have to be vendored and ported to rc3.
- The prelude and the port text are COPIES inside KswPort.lean; the diff in `ksw_run.sh` guards the port text, nothing
  guards the prelude copy (10 lines, `Nano/Main/Prelude.lean:6-15`).
- Fixed parameters: scoring, T, B, e are constants. Parameters would be extra input words; variable `B` needs the row
  loops on fuel 2B+1 and a Buf of 3(2B+1) words; the proof's 7-case splits (`buf_get`/`buf_set`) would have to become
  general list lemmas (est. 1 day).
- Genome is a byte list, not lean-align's packed `PGen` (`GRead` instance); the proved kernel is generic over `GRead`,
  the port uses the `ByteArray` instance.
- RISC-V check is 60 inputs; the Lean differential test 3006. `semrun`, ARM: not run.
