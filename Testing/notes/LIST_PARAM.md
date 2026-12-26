# LIST_PARAM: which rule restricts `List UInt8` parameters (FEATURE_BLOCKERS #24), and what lifting it costs

Branch `keep_round1_listparam`, base `keep_round1_final-green` @ 52b8f82f. 2026-12-26.
**No compiler, proof or Spec change.** Stopped before the lift: it needs a change of the reference grammar (a statement
word of the headline) and an owner choice between two designs (§4). Landed: this note, probes
(`Testing/nano/listparam/`), the row update. Kernels gained: 0.

## 1. The rule

It is a typing rule of the parser, not a name rule, not ownership, not codegen:

- `ParSpec.pickPs` (Nano/Parser/ParSpec.lean:355), used by `bindSlots 0 false` (plain defs) and `stateKinds false`
  (fuel loops): **the first `List UInt8` parameter that is alone in its binder group is the INPUT** (`Ps.inp`, width 0,
  no slot); every other `List UInt8` is a one-word byte buffer (`Ps.sh .ls`).
- An input parameter takes only an input-typed argument (`tyMatch .inp .inp`), i.e. the caller's own input variable; the
  argument is dropped (`dropInp`). An input variable is usable only as the first operand of `rd` / `len` / `len'` or as
  such an argument. A buffer is usable in `put`, as a result, as a buffer argument; there is no read of a byte buffer.
- So in `def w8 : Nat → UInt64 → List UInt8 → List UInt8 | 0, v, o => o | n + 1, v, o => w8 n (v >>> 8) (put o v)` the
  parameter `o` is typed as the input: `put o v`, the result `o` and the argument `[]` are type errors. With a
  `List UInt8` parameter before it (`x`), `o` is a buffer. The name plays no role.
- Par1 is stricter than ParSpec in one case: a multi-name group `(a b : List UInt8)` before any input is a pair of buffers
  in ParSpec, and rejected by Par1 (`v133`, "fix J"; ParRun.lean:503). Par1's def rows store parameter shape codes only;
  "callee parameter i is the input" is recomputed as "first List code" (`v210` / `ParRun.inpMatch`), and the layer-2
  invariant `ParRunHdr.InpInv` says: the input is exactly the first List code, and a def without input has no List code.

Probes (`python3 Testing/nano/listparam/run.py`: B2's verdict, Lean accepts all 15, accepted ones = Lean `#eval` on
qemu-riscv64):

| probe | B2 |
|---|---|
| only list parameter is the output `o` (plain def `a1`, fuel loop `b3`, natural `fnv1a_out_param` `c1`) | rejected |
| the same, parameter named `x` (`a2`) | rejected |
| buffer before the input (`a4`) | rejected |
| `(a b : List UInt8)` with no input (`a9`) | rejected (ParSpec accepts) |
| input named `q`, `m`'s parameter named `zz` / `inp` (`a3`, `b4`) | accepted |
| unused input first, then the buffer (`a5`: the kernels' workaround) | accepted |
| input + 2 or 3 buffers, `(a b : List UInt8)` after the input (`a6`, `a7`, `a8`) | accepted |
| input after a word state, before the buffer (`b5`) | accepted |
| **buffer as a tuple component, no input: `UInt64 × List UInt8` as loop state (`b1`) or parameter (`b2`)** | accepted |

What is already free: any names, the input at any position, any number of buffers after the input, buffers in tuples.
The single restriction: **a def whose first lone `List UInt8` parameter is meant as a buffer.**

Workarounds today, both Lean-valid: pass the input along (the 13 kernels), or put the buffer in a pair:
`def w8 : Nat → UInt64 × List UInt8 → List UInt8 | 0, s => let (v, o) := s; o | n + 1, s => let (v, o) := s; w8 n (v >>> 8, put o v)`.

## 2. Why it exists

- The input is not a heap value: `Sem`'s prims 1–3 read `cx.inp` (SemCore.lean:46-48), Gen keeps its base / length in
  `t3` / `t4` (Gen.lean:4). A byte buffer is a heap word array that `put` updates in place. Lean gives both the type
  `List UInt8`; nano must decide per parameter which one it is, before the body (the slot numbers depend on the
  width 0 / 1), and chose the position.
- Ownership (`OwnSpec`, kinds 0 / 1 / 2) only sees slots; the input has none. It does not restrict the number, order or
  names of buffer parameters, and it needs no change for a def without input (probes `b1`, `b2`, `a6`, `a7`).
  MEMORY_DESIGN.md (branch `keep_round1_memory-design`) does not treat the input as a value; making it one
  (`let y := x`, `put x 1`, the rest of row #24) is the memory-model change and is not touched here.

## 3. Why it was not lifted here

- `ParSpec.refParse` / `pDefs` is the reference grammar: `emitXs` (ExprSpec.lean:411) and `pOf` use it, so the rule is
  part of what the headline theorems say (file is under `Nano/`, not `Spec/`; the theorem text would not change, its
  meaning would).
- The parser proof is soundness only (Par1 accepts ⇒ `refParse = some p`). The obvious rule "try today's typing, else
  all buffers" (B below) makes an accepted second attempt sound only if the first attempt fails **in the grammar**, i.e.
  it needs completeness of Par1 for one def, which is not proved. A rule Par1 can follow with soundness alone must be a
  decidable function of the tokens (A below), and that is a language-definition choice for the owner.
- Either way Par1 changes in the binder / state handlers, the def row and the call validation, with its layer-2 and
  layer-3 proofs. FEATURE_BLOCKERS rows #3 and #19 were stopped as "multi-day" for changes of this kind.

## 4. What would have to change (no memory-model change, no `Spec/` change)

Grammar side is one flag: `pDef` passes an initial `used : Bool` to `stateKinds` / `bindSlots` instead of `false`
(`true` = every `List UInt8` parameter of the def is a buffer). Prototype: `Testing/nano/listparam/proto_spec.py`
(copies ParSpec.lean, not built by lake).

| design | rule for the flag | grammar | needs |
|---|---|---|---|
| A | `true` iff the def's tokens contain `put p`, `p` = name of the first lone `List UInt8` parameter | deterministic, token-local, but a typing decision by token adjacency (a `let p := []` shadowing the input flips it; a buffer only passed on or returned is still typed as input) | soundness only |
| B | today's rule; if the def does not parse, `true` | clean ordered choice | completeness of Par1 per def (new), or a relational `ParsesProgram` (changes `pOf` / `emitXs`) |

Prototype result, both designs: the natural `fnv1a_out_param` and the 13 kernels with `x` removed from `w8` / `dec`
(13 of 13; Lean gives the committed cases for all 13) parse; every program today's rule accepts (14 kernels, 10 probes)
parses to the same words. Neither design accepts a buffer before the input (`a4`).

Files for design A (estimate, not measured: 6–10 days, most of it layer 3):
- `ParSpec.lean`: the flag, the criterion (`defToks`, `putOcc`, `firstLst`, ≈ 30 lines), `#guard`s; `ParInduct` unchanged
  (no new mutual clause).
- `Par1.lean`: a token scan at the def header (fuel loop: look ahead to the zero arm for the name), a "no input" flag in
  the def row or a state word; `v133` / `v136` (binder, loop state: `v201` / `v203` or the flag), `v210` / `v205`
  (callee input = first List code **unless** the row's flag), drop "fix J" where the flag is set.
- Layer 2: `ParRun.lean` (`DefR`, `inpMatch`, `nodeOK`, steps 68 / 74), `ParRunHdr` (`InpInv` gets the flag case; 71
  uses of `pickPs` / `bindSlots` / `stateKinds`), `ParRunLoop` (47), `ParRunDef` (9), `ParRunCall*`, `ParRunWF*` for the
  new field. Layer 3: `ParInvHdr` (739 lines), `ParInvAssign` (507), `ParInvArm` (521), the row representation
  (`RowRep`), a loop lemma for the scan.
- `MainTyP.lean` (32 uses), `SelfOKP.lean` (1): generalise over the flag. `ExprSpec` (`leadInp`, `inps`, `inpX`), `OwnSpec`,
  `Sem`, Gen and the three back ends handle `Ps.inp` / slots generally: expected unchanged, not checked by a build.
- Regenerate: `B2.bin` / `B3.bin` / `GA_arm.bin`, `Nano/SelfHost/{Cert,SrcLink}`, `Expr/LeanC`, `generated.sha256`;
  gates RISC-V, ARM, x86.

Design B adds the completeness proof (guess: weeks) or the relational statement change (owner).

## 5. Checks run on this branch

No Lean source changed, so no build, fixpoint or headline can differ from 52b8f82f. Run here: `spec_check.sh` (16 files match),
`generated.py --check` (222 as recorded), `Testing/nano/listparam/run.py` (15 probes OK). Not run: `sorry_scan.sh` and `main_checks.sh`
(`ROOT=1` / `X86=1`): they need lake with `../deps` (Sail RV model, Kraken), absent on this box; no file they read was
touched.
Natural kernel variants (branch `keep_round1_kernels`) on the unchanged B2: 2 of 14 accepted, as before.
