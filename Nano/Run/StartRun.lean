/- Machine bridge (Opus box E): the start code on the J machine, shared definitions: `Entry` (the state at main's
entry: heap top t5 = a2 + 240, below it the words of the empty heap, expression stack t6 = E0 = the word below sp rounded down to 8, which holds the length of the output block (a4), ra / s0 saved at a2 / a2 + 8, input
registers t3 / t4), the copy loop `loopJ`, `KeepT`, `At` helpers.  Run theorems: StartSafe.lean / StartAllS.lean. -/
import Nano.Run.StartCode
import Nano.Run.AllocRun
namespace Templates
open CallProbe

/-- the state at main's entry -/
structure Entry (s0 s1 : St) (S E0 : Nat) : Prop where
  x0 : s1.x 0 = 0
  x1 : s1.x 1 = UInt64.ofNat (s0.b + s0.lo (S + 15))
  x8 : s1.x 8 = s0.x 8
  x12 : s1.x 12 = s0.x 12
  x13 : s1.x 13 = s0.x 13
  x28 : s1.x 28 = s0.x 10
  x29 : s1.x 29 = s0.x 11
  x30 : s1.x 30 = UInt64.ofNat ((s0.x 12).toNat + 240)
  x31 : s1.x 31 = UInt64.ofNat E0
  m : s1.m = initM ((s0.x 12).toNat + 16) (upd (upd (upd s0.m E0 (s0.x 14)) (s0.x 12).toNat (s0.x 1)) ((s0.x 12).toNat + 8) (s0.x 8))
  b : s1.b = s0.b
  ly : s1.ly = s0.ly

/-- the copy loop of the start code (words S+27 .. S+33) -/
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
theorem Entry.rel {s0 s1 : St} {S E0 : Nat} (en : Entry s0 s1 S E0) (ha8 : (s0.x 12).toNat % 8 = 0)
    (hroom : (s0.x 12).toNat + 240 ≤ E0) (h62 : E0 < 2 ^ 62) :
    HRel ((s0.x 12).toNat + 16) s1 (startH ((s0.x 12).toNat + 16)) := by
  have n27 : nSizes = 27 := rfl
  refine ⟨by omega, by show _ ≤ _ + 8 * nSizes + 8; omega, by rw [en.x31, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hroom, by show ((s0.x 12).toNat + 16 + 8 * nSizes + 8) % 8 = 0; omega, ?_, fun a v _ _ h => ?_⟩
  · rw [en.x30, UInt64.toNat_ofNat']; show _ = (s0.x 12).toNat + 16 + 8 * nSizes + 8; omega
  · simp only [startH] at h; rw [en.m]; unfold initM
    split at h
    · cases h; rename_i e; rw [ite_eq_left e]
    · rename_i e; rw [ite_eq_right e]; split at h
      · cases h; rename_i e; rw [ite_eq_left e]
      · cases h

theorem startH_al {hb : Nat} (h : hb % 8 = 0) : ∀ a v, (startH hb).m a = some v → a % 8 = 0 := fun a v hv => by
  simp only [startH] at hv; split at hv
  · omega
  · split at hv
    · omega
    · cases hv

end Templates
