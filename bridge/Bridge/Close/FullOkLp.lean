/- FullOk for every emitXs-accepted program, with the loop slice as the only input.
   Slices: aux/cs (FullPEv, CLOSE-PORT), pd (PdNok, ENTRY-SRC), it (FullOkEv, EXPR-1). -/
import Bridge.Close.FullPEv
import Bridge.Close.PdNok

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.GenNorm

/-- **FullOk from the `.lp` slice alone** -/
theorem fullOk_emitXs_of_lp {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    (hlp : Ev2 fun K kf => LpOk K kf (renameProg o)) : Ev2 fun K kf => FullOk K kf (renameProg o) :=
  fullOkEv_of_kinds (aux_slice h) (cs_slice h) (pdSlice_emitXs h) (itSlice _) hlp

end Bridge.Close
