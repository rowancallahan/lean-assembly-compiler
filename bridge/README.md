# bridge — nano's `Ev` ↔ con-leche's `Denotes`

A separate Lake package on con-leche's toolchain (4.35.0-rc3), requiring con-leche (pinned rev in `lakefile.toml`). It
gives the MODEL half of the headline: for an emitted program `o`, a con-leche model in which `o`'s main denotes what
nano's big-step semantics `Ev` computes. `Main/` compiles these same sources together with nano's.

| path | what | entry points |
|---|---|---|
| `Bridge/Real/` | the translation and the semantic engine against REAL con-leche: `Tr` (`tr`, `trName`: Expr `X` → con-leche `Expr`), `NanoDen` (`encL`), `Engine*` (typing soundness), `Nano*Den` (per-construct denotation lemmas) | `Tr.lean`, `NanoDen.lean`, `Engine.lean` |
| `Bridge/*.lean` | the general theorem over any accepted stream: `GenNorm` (λ-lifting), `GenR` (invariant), `GenCases`/`GenOps`/`GenIte`/… (cases), `GenMain` (`general`); `Transfer`, `ModelExists2` (`model_exists'`); `Main` (per-construct demos) | `GenMain.lean` |
| `Bridge/Gen/` | the generator: an emitted program ↦ con-leche records (`Prog.genDef`, `Gen`), Bool checks (`GenOkF`, `Check`), front-end facts for every `emitXs`-accepted program | `Gen/README.md` |
| `Bridge/Close/` | checker-free: ONE prelude acceptance, no per-program con-leche run (`close_prog`, `envClose`, `PreludeOk`) | `Close/README.md` |
| `lakefile.toml` | libs `NanoExpr` (nano's Expr closure from `../Nano`), `NanoC`, `BridgeReal` (all bridge modules; built by main_checks) | |

Build: `lake build BridgeReal` (main_checks step `bridge`), then `lake env lean ../Testing/denotes_real/CloseE2E.lean`
(step `close_e2e`). The one external check: `Testing/denotes_real/check_prelude.sh` (Testing/TRUST.md).
