/- NAT-TRIAL: `nano_defs NS "FILE"` (path from the folder where lake runs): reads a nano text with nano's reference front end (`emitXs`) and defines
`NS.X_f`, `NS.T_f` for each def `f`, `NS.table` and `NS.src`. Untrusted: a wrong table makes `emitXs src = .ok table` or a proof fail. -/
import ProofGen
open Lean Meta Elab ProofGen
namespace NatTrial
elab "nano_defs " ns:ident f:str : command => do
  let bytes ← IO.FS.readBinFile f.getString
  let o ← match ExprSpec.emitXs bytes.toList with
    | .ok o => pure o | .error w => throwError "nano_defs: nano's front end rejects {f.getString}: {w}"
  let nn := (← getCurrNamespace) ++ ns.getId
  Command.liftTermElabM do
    let addDef (n : Name) (type value : Expr) := addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := ReducibilityHints.abbrev, safety := .safe })
    let xx := mkApp2 (mkConst ``Prod [0, 0]) xT xT
    let row := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) xx
    let mut rows := []
    for (s, t, x) in o do
      let tn := nn ++ Name.mkSimple s!"T_{s}"; let xn := nn ++ Name.mkSimple s!"X_{s}"
      addDef tn xT (ofX t).e
      addDef xn xT (ofX x).e
      rows := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``String) xx (mkStrLit s) (mkApp4 (mkConst ``Prod.mk [0, 0]) xT xT (mkConst tn) (mkConst xn)) :: rows
    addDef (nn ++ `table) (mkApp (mkConst ``List [0]) row) (listE row rows.reverse)
    addDef (nn ++ `src) (mkApp (mkConst ``List [0]) (mkConst ``UInt8)) (listE (mkConst ``UInt8) (bytes.toList.map toExpr))
end NatTrial
