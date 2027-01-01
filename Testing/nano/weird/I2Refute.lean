/- Round ten, I2 retracted, the coordinator's requested refutation: a "refuse-all" stand-in for
`Box.perform` disagrees with the real `perform` on an ALLOWED READ where the driver succeeds, so
a one_round-shaped equation could not hold for it. Minimal instance, fully concrete; kept small
(a 1-byte world) so the disagreement is visible by LENGTH alone, no need to unfold 512-byte blocks. -/
import Box.Interface

namespace Round10I2
open Box

def someDisk : Disk := fun _ => Vector.replicate 512 (0 : UInt8)

/-- a driver that always succeeds a read, giving back a block of all 1s -/
def goodDriver : Driver where
  read := fun _ _ _ => some (Vector.replicate 512 (1 : UInt8))
  write := fun _ d _ _ => (d, true)

/-- a trivial adapter -/
def triv : Adapter UInt64 Unit where
  enter := fun _ _ r m => (.call, r, m)
  call := fun _ => ⟨0, 0, 0, 0⟩
  answer := fun _ x => x

/-- starting world: 1-byte memory, untouched disk -/
def w0 : World UInt64 := ⟨0, [0], someDisk, [], false⟩

set_option maxRecDepth 4000 in
/-- the real `perform`, on an allowed read with this driver, LOADS the 512-byte block: the
resulting memory has length 512, not 1 -/
theorem perform_read_real : (perform triv goodDriver 0 w0 (.read 0 0)).memory.length = 512 := by
  simp [perform, goodDriver, store, w0]

/-- a "refuse-all" stand-in: whatever the Act, touches nothing -/
def performRefuseAll {R S} (_ : Adapter R S) (_ : Driver) (_ : Nat) (w : World R) (_ : Act) : World R := w

set_option maxRecDepth 4000 in
/-- on the SAME allowed read, performRefuseAll leaves memory at length 1: it disagrees with what
the real kernel's next state has to be (length 512), so no one_round-shaped equation
"performRefuseAll .. = the real kernel's reached state" could hold for this call. -/
theorem performRefuseAll_disagrees :
    (performRefuseAll triv goodDriver 0 w0 (.read 0 0)).memory.length ≠
      (perform triv goodDriver 0 w0 (.read 0 0)).memory.length := by
  rw [perform_read_real]
  simp [performRefuseAll, w0]

end Round10I2
