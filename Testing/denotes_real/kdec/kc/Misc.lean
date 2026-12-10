/- Bridge.KC.Misc: the whole-table conjuncts of the chunked `progOnlyB 100000 100000 oC` check. -/
import Bridge.KC.Base
set_option maxRecDepth 1000000
namespace Bridge.KC
open ConLeche ExprSpec Bridge.Gen Bridge.GenNorm Bridge.Real Bridge.Real.Engine Bridge.Real.VType
namespace Misc

theorem len : oC.length ≤ 341 := by decide +kernel
theorem prim : oC.all (fun e => primSig e.1 == none) = true := by decide +kernel
theorem res : resNames.all (fun n => (oC.lookup n).isNone) = true := by decide +kernel
theorem main : (xsh (sigOf oC) 100000 [ParSpec.Sh.ls] NanoTiny.mainX == some ParSpec.Sh.ls) = true := by decide +kernel
theorem flat : GenMain.sigFlatB oC = true := by decide +kernel
theorem thms : GenTabs.thmsAll.all P = true := by decide +kernel
theorem dh : defHs oC = DH := by decide +kernel

end Misc
end Bridge.KC
