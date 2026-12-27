/- NAT-TRIAL: `nano_defs NS "FILE"` (path from the folder of the Lean file): reads a nano text with nano's reference front end (`emitXs`) and defines
`NS.X_f`, `NS.T_f` for each def `f`, `NS.table` and `NS.src`. Untrusted: a wrong table makes `emitXs src = .ok table` or a proof fail. -/
import Terms
import TextCheck
open Lean Meta Elab ProofGen
namespace NatTrial
elab "nano_defs " ns:ident f:str : command => do
  let bytes ← IO.FS.readBinFile (((← getFileName) : System.FilePath).parent.get! / f.getString)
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
    TextCheck.addSrc nn bytes.toList

/-- `nano_reads NS "FILE"` (after `nano_defs`): the theorem `NS.reads : emitXs NS.src = .ok NS.table`, checked by the kernel -/
elab "nano_reads " ns:ident f:str : command => do
  let bytes ← IO.FS.readBinFile (((← getFileName) : System.FilePath).parent.get! / f.getString)
  let nn := (← getCurrNamespace) ++ ns.getId
  Command.liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) do
    let tab := mkConst (nn ++ `table)
    let some h ← TextCheck.check nn bytes.toList tab addThm | throwError "nano_reads: this text needs the slow check"
    let xx := mkApp2 (mkConst ``Prod [0, 0]) xT xT
    let row := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) xx
    addThm (nn ++ `reads) (← mkEq (mkApp (mkConst ``ExprSpec.emitXs) (mkConst (nn ++ `src)))
      (mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``String) (mkApp (mkConst ``List [0]) row) tab)) h
end NatTrial
