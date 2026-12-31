/- Bridge.Gen.EqHead: the head `Eq`, stored as Lean declares it. -/
import Bridge.Real.IndHeads
import Bridge.GenIte

namespace Bridge.Gen
open ConLeche Bridge.Real Bridge.Real.Engine
open Bridge.Real.NanoDen (nm)

def eqHead : Head := ⟨[nm "u_1"], [.sort (.param (nm "u_1")), .bvar 0, .bvar 1], .sort .zero⟩

/-- the stream declares `Eq` with this type -/
def eqPin (ds : Array Declaration) : Bool := IndHeads.blocksOk ds [((nm "Eq", eqHead), [])]

theorem eq_stored {ds : Array Declaration} {env : Env} (hst : Stores ds env) (hpin : eqPin ds = true) :
    NanoDen.IndStored env [(nm "Eq", eqHead)] := IndHeads.indStored_blocks hst hpin

end Bridge.Gen
