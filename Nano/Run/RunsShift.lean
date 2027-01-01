/- Opus box E: the statement `ShiftInv` that the exact out-of-memory threshold (`CompileRunsL`) needs (proof: box D).
`RSV ov p x T hb u` is the kinded meaning of C's main run with heap base `hb` (= work base + 16) and `u` usable bytes above
it (stack top `hb + u`).  `ShiftInv`: whether the run runs out of room does not depend on WHERE the 8-aligned block
lies (in the RAM range the calling convention allows), only on its usable size. -/
import Nano.SelfHost.Bridge.GenP
import Nano.Run.NdTop
import Nano.SelfHost.Bridge.SemX
import Nano.SelfHost.Bridge.MainBridge
import Nano.Main.SemDefs
namespace NanoMain
open Templates ParSpec

/-- C's main run at heap base `hb` with `u` usable bytes; `ov`: the defs whose code is written by hand (none, but for `compileWith`) -/
def RSV (ov : Nat → Option HandRun) (p : List DefA) (x : List UInt8) (T : Buf) (hb u : Nat) : Except Fail (List UInt64 × Hp) :=
  semAtF (pcOf κC hb (UInt64.ofNat x.length) (inpW x) T ov) p (p.length - 1) [] (hb + u) (startH hb)

/-- **shift invariance of running out of room** (for typed linear programs, inputs ≤ 2^20 bytes) -/
def ShiftInv (ov : Nat → Option HandRun) (p : List DefA) : Prop :=
  ∀ (x : List UInt8), x.length < 2 ^ 64 → ∀ (T : Buf) (hb hb' u : Nat), hb % 8 = 0 → hb' % 8 = 0 →
    2 ^ 31 ≤ hb → 2 ^ 31 ≤ hb' → hb + u ≤ 2 ^ 32 → hb' + u ≤ 2 ^ 32 →
    (RSV ov p x T hb u = .error .room ↔ RSV ov p x T hb' u = .error .room)

end NanoMain
