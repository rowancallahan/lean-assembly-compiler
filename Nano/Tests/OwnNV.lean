/- Nano/Tests/OwnNV: the assumptions of the ownership stage's theorem can be met.  `pOk`: `def f (b : Buf) := let c := bpush b 7; c` (the parameter
is used up once) is accepted and nothing is written into it; `exOld`, main = `bpush bnew (bsize bnew)`, comes back as `pFree`: the list that `bsize` has read is freed.
`pAlias` (`b` is read after `bpush b 7` used it up) is refused. -/
import Nano.SelfHost.Bridge.DropTop
namespace NanoMain
open C ParSpec OwnP
open NumP (kids)

def pOk : List DefA := [⟨0, 1, 2, 0, 1, .letE 1 1 (.prim 9 [.loc 0 1, .const 7]) (.loc 1 1)⟩]
def pAlias : List DefA := [⟨0, 1, 2, 0, 1, .letE 1 1 (.prim 9 [.loc 0 1, .const 7]) (.loc 0 1)⟩]

theorem pOk_acc : o41 (serialize pOk) = serialize pOk := by decide +kernel
#guard o41 (serialize pAlias) == []
#eval (o41 (serialize [exOld])).map UInt64.toNat
end NanoMain
