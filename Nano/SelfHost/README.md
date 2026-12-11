# Nano/SelfHost: C's own source text is compiled correctly by C

## Contents
| folder | what |
|---|---|
| `Cert/` | The meaning certificate `Cert.sem_C`: the meaning of C's source text is C's Lean function. Hand-written: `Rules`, `Tac`, `Asm`, `OutSpec`. **GENERATED** (`Testing/nano/v2self/cert/gen_cert.py`, do not edit): `PC`, `Specs`, `Defs*`, `All` |
| `CertArm/` | `Src.lean` only, **GENERATED** (same script, target `arm`): the `rv2arm` translator as Lean defs (namespace `RA`), imported by `Nano/Run/ArmRA.lean`. There is no certificate here (removed; see `Testing/notes/ARCHIVE.md`) |
| `SrcLink/` | C's text lexes and parses to `Cert.PC.all` (`SrcGen.link_pc`). Hand-written: `SrcLink.lean`. **GENERATED** (`Testing/nano/v2self/srclink/gen.lean`): `Data*`, `Chk*`, `Chain`, `Top` |
| `Bridge/` | Hand-written. `MainBridge*` (nano semantics ⇐ machine semantics), `MainConv`/`MainConvX`/`MainConvF` (converse), `MainShift1..4` (`shiftInv`), `MainSelfGuard`, `MainOk`, `MainTy`, `SemX`, `SemXSelf` |

## Role
`Cert` and `SrcLink` turn "C is correct for every source" into "C compiled by itself is correct": the text of C is
certified (`Cert`) and shown to be what the parser reads (`SrcLink`). Used by `Nano/Main/SelfC.lean`, `SelfLink.lean`.

`Bridge` is not specific to self-hosting. It relates the machine-level semantics to the spec `Sem` for every parsed
program, and lower folders import it: `Nano/Run/{GenMain,SemCases,CapRun,RunsShift}.lean`,
`Nano/Ownership/MainKeep.lean`, `Nano/Parser/MainTyP.lean`, `Nano/Main/{TopOn,RunsTopO}.lean`.

Namespaces do not follow the folder names: `Cert` (and `Cert.PC`, `Cert.Sh` for the output shadows) in `Cert/`; `RA`
in `CertArm/Src.lean`; `SrcLink` in `SrcLink/SrcLink.lean` but `SrcGen` in the generated SrcLink files; `NanoMain` in
`Bridge/Main*.lean` and `Templates` in `Bridge/SemX*.lean`.

## Decisions
Certificates are generated and checked by the kernel rather than proved by hand (C's text has hundreds of defs).
Regenerate after any change to C's source: `Testing/scripts/generated.py --list` gives the commands, inputs and
recorded hashes; `--check` flags hand edits and stale outputs.

## Check
`lake build Nano.SelfHost.Cert.All Nano.SelfHost.SrcLink.Top`.

## Limits
Generated files are large and many. Their number changes at every regeneration (see
`ls Nano/SelfHost/Cert Nano/SelfHost/SrcLink`). They must be regenerated, never patched.
