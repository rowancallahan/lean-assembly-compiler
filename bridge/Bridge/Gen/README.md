# bridge/Bridge/Gen — the record generator

An emitted program `o` (Expr table) ↦ the con-leche records that describe it, and the Bool checks that let the general
theorem use them.

* Records: `Prog.lean` (`genDef`: plain defs keep their value; fuel loops become their `Nat.rec` translation), `Gen.lean`
  (records + stored equations), `Infer`/`InferN`/`InferSubst` (types of aux defs; `InferN` completeness), `DefTab`,
  `AuxTab`, `MidTab`, `KDs`/`KDec`/`KProg`/`KChunk`.
* Checks: `Check.lean` (`hasDefn`, `hasThm`: stream-check helpers), `Frag.lean` (`GenOkF`, the one Bool check for `GenMain.general_frag`),
  `*Ok.lean` (`ThmOk`, `AllEqsOk`, `DefEqsOk`, `AuxEqsOk`, `PreThmsOk`, `IteThmsOk`, `XshOk`, `NamesOk`).
* Facts for EVERY `emitXs`-accepted program (no per-program run): `ProgAll`, `ProgCkFacts`, `MainSig`, `RenProg`,
  `ShapeB`, `EmitScope`, `Ann`, `Calls`, `NoFuel`, `NoContZ`, `DdAll`, `ProgMono`.
* Source writers: `Write`, `LeanSrc`.

Used by `Bridge/Close` and, through `Frag`, by `Main/Joint.lean`.

Kind: proof (the generator and checker definitions exist for the proof; nothing here runs in the compiler), except
`Prog.lean` (`genDef`), a spec definition of the headline.

| kind | files | lines |
|---|--:|--:|
| spec | 1 | 124 |
| proof | 47 | 9,648 |
| total | 48 | 9,772 |

Lines are `wc -l` over the `*.lean` files of this folder, `InferN/` included (spec = `Prog.lean`).
