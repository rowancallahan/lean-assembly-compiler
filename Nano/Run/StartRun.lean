/- Machine bridge (Opus box E): the start code on the J machine, shared definitions: `Entry` (the state at main's
entry: heap top t5 = a2 + 24, the cell below it 0, expression stack t6 = sp rounded down to 8, ra / s0 saved at a2 / a2 + 8, input
registers t3 / t4), the copy loop `loopJ`, `KeepT`, `At` helpers.  Run theorems: StartSafe.lean / StartAllS.lean. -/
import Nano.Run.StartCode
import Nano.Run.HeapEV
namespace Templates
open CallProbe

/-- the state at main's entry -/
structure Entry (s0 s1 : St) (S : Nat) : Prop where
  x0 : s1.x 0 = 0
  x1 : s1.x 1 = UInt64.ofNat (s0.b + s0.lo (S + 13))
  x8 : s1.x 8 = s0.x 8
  x12 : s1.x 12 = s0.x 12
  x13 : s1.x 13 = s0.x 13
  x28 : s1.x 28 = s0.x 10
  x29 : s1.x 29 = s0.x 11
  x30 : s1.x 30 = UInt64.ofNat ((s0.x 12).toNat + 24)
  x31 : s1.x 31 = (s0.x 2 >>> 3) <<< 3
  m : s1.m = upd (upd (upd s0.m (s0.x 12).toNat (s0.x 1)) ((s0.x 12).toNat + 8) (s0.x 8)) ((s0.x 12).toNat + 16) 0
  b : s1.b = s0.b
  ly : s1.ly = s0.ly

/-- the copy loop of the start code (words S+22 .. S+28) -/
def loopJ : List J := [.beq 7 0 7, .ld 15 6 0, .sb 15 14 0, .addi 6 6 8, .addi 14 14 1, .addi 7 7 (-1), .jal 0 (-6)]

theorem At.dt {C : List J} {p : Nat} {l : List J} (h : At C p l) (k n : Nat) (hk : k + n ≤ l.length) :
    At C (p + k) ((l.drop k).take n) := by
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  rw [Nat.add_assoc, h (k + i) (by omega)]
  simp [show i < n by omega]

theorem Star.pc_step {C : List J} {a : Nat × St} {p p' : Nat} {t : St} (h : step C a = some (p, t)) (e : p = p') :
    step C a = some (p', t) := e ▸ h

/-- the cells the tail reads after main: ra / s0 save slots and the result buffer's byte words -/
def KeepT (A2 P N : Nat) (c : Nat) : Prop := c = A2 ∨ c = A2 + 8 ∨ ∃ j, j < N ∧ c = P + 16 + 8 * j

/-- the heap relation at main's entry -/
theorem Entry.rel {s0 s1 : St} {S : Nat} (en : Entry s0 s1 S) (ha8 : (s0.x 12).toNat % 8 = 0)
    (hroom : (s0.x 12).toNat + 24 ≤ ((s0.x 2 >>> 3) <<< 3).toNat) (h62 : ((s0.x 2 >>> 3) <<< 3).toNat < 2 ^ 62) :
    HRel ((s0.x 12).toNat + 16) s1 (startH ((s0.x 12).toNat + 16)) := by
  refine ⟨by omega, Nat.le_add_right _ _, by rw [en.x31]; exact hroom, by show ((s0.x 12).toNat + 16 + 8) % 8 = 0; omega, ?_, fun a v _ _ h => ?_⟩
  · rw [en.x30, UInt64.toNat_ofNat']; show _ = (s0.x 12).toNat + 16 + 8; omega
  · simp only [startH] at h; split at h
    · rename_i e; subst e; cases h; rw [en.m, upd_same]
    · cases h

theorem startH_al {hb : Nat} (h : hb % 8 = 0) : ∀ a v, (startH hb).m a = some v → a % 8 = 0 := fun a v hv => by
  simp only [startH] at hv; split at hv
  · omega
  · cases hv

end Templates
