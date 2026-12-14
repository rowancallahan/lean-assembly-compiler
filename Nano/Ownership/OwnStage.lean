/- Nano/Ownership/OwnStage: `own_stage`, the ownership stage on parsed programs; its conclusion is `NanoMain.LinearK`
(Nano/Main/Sem.lean) unfolded.  `serialize` writes numbers mod 2^64, so `Bnd` and `|serialize p| < 2^64` are premises.
`Bnd` is proved from the parser width cap in Nano/Main/ParCapBnd.lean (`bndStage`). -/
import Nano.Ownership.OwnPProg
import Nano.Ownership.OwnWF
namespace OwnP
open C OwnSpec ParSpec

theorem own_stage {ts : List UInt64} {p : List DefA} (hp : ParsesProgram ts p) (hb : OwnWF.Bnd p)
    (hlen : (serialize p).length < 2 ^ 64) (h : o41 (serialize p) ≠ []) :
    ∃ Ks, progOk [] [] Ks p = true ∧ ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2 :=
  o41_sound p (fun d hd => OwnWF.parsed_wfp hp hb d hd) hlen h

end OwnP
