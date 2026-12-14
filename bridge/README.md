# bridge — nano's `Ev` ↔ con-leche's `Denotes`

A separate Lake package on con-leche's toolchain (4.35.0-rc3), requiring con-leche (pinned rev in `lakefile.toml`). It
gives the MODEL half of the headline: for an emitted program `o`, a con-leche model in which `o`'s main denotes what
nano's big-step semantics `Ev` computes. `Main/` compiles these same sources together with nano's.

| path | kind | what | entry points |
|---|---|---|---|
| `Bridge/Real/` | spec: `Tr.lean` (`tr`, `trName`); proof: the rest | the translation and the semantic engine against REAL con-leche: `Tr` (`tr`, `trName`: Expr `X` → con-leche `Expr`), `NanoDen` (`encL`), `Engine*` (typing soundness), `Nano*Den` (per-construct denotation lemmas) | `Tr.lean`, `NanoDen.lean`, `Engine.lean` |
| `Bridge/*.lean` | proof | the general theorem over any accepted stream: `GenNorm` (λ-lifting), `GenR` (invariant), `GenCases`/`GenOps`/`GenIte`/… (cases), `GenMain` (`general_frag`); `Transfer`, `ModelExists2` (`model_exists'`) | `GenMain.lean` |
| `Bridge/Gen/` | spec: `Prog.lean` (`genDef`); proof: the rest (incl. the generator's definitions) | the generator: an emitted program ↦ con-leche records (`Prog.genDef`, `Gen`), Bool checks (`GenOkF`, `Check`), front-end facts for every `emitXs`-accepted program | `Gen/README.md` |
| `Bridge/Close/` | spec: `Rename.lean`, and `Final.lean`'s `PreludeOk`/`envClose` (file is proof); proof: the rest | checker-free: ONE prelude acceptance, no per-program con-leche run (`close_prog`, `envClose`, `PreludeOk`) | `Close/README.md` |
| `Bridge/Common/` | proof | facts shared by `Gen/` and `Close/` that need no program: `Ren.lean` (the renaming `Close.renX` / `renN` commutes with `lift` / `inst` / `uses` / `dropHead`, inversion, reserved names fixed) | `Common/Ren.lean` |
| `lakefile.toml` | build | libs `NanoExpr` (nano's Expr closure from `../Nano`), `NanoC`, `BridgeReal` (all bridge modules; built by main_checks) | |

No running code here: everything is the proof that the emitted program means what `Ev` says.

| kind | files | lines |
|---|--:|--:|
| spec | 3 | 378 |
| proof | 203 | 40,783 |
| total | 206 | 41,161 |

Lines are `wc -l` over the `*.lean` files under `Bridge/` (spec = `Real/Tr.lean`, `Gen/Prog.lean`, `Close/Rename.lean`).

Build: `lake build BridgeReal` (main_checks step `bridge`), then `lake env lean ../Testing/denotes_real/CloseE2E.lean`
(step `close_e2e`). The one external check: `Testing/denotes_real/check_prelude.sh` (Testing/TRUST.md).

Design notes cited in file headers by bare name (`DENOTES_SPIKE.md`, `DENOTES_GENERAL` §x, `EXPR.md` §x) are in
`Testing/notes/archive/`.
