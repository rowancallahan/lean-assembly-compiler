/- Bridge.Close.FullOkMain (EXPR-1): **FullOk at all large fuels for every program the front end accepts**, from the
five slices. The loop slice is the hypothesis `hlp`; `FullLpMain.lpSlice_emitXs` proves it for every accepted program. -/
import Bridge.Close.FullOkEv
import Bridge.Close.FullPEv
import Bridge.Close.PdNok

namespace Bridge.Close
open ExprSpec

theorem fullOkEv_emitXs {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    (hlp : Ev2 fun K kf => LpOk K kf (renameProg o)) :
    Ev2 fun K kf => FullOk K kf (renameProg o) :=
  fullOkEv_of_kinds (aux_slice h) (cs_slice h) (pdSlice_emitXs h) (itSlice _) hlp

end Bridge.Close
