import ConLeche.Kernel.Name
open ConLeche
def loopH : Nat → UInt64 → UInt64 | 0, h => h | n + 1, h => loopH n (mixHashK h n.toUInt64)
#eval loopH 20000 0
set_option maxRecDepth 200000 in
theorem b : loopH 20000 0 == loopH 20000 0 := by decide +kernel
