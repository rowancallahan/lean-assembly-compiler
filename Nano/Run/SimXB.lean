/- Machine bridge (Opus box E): Gen's words are the safe layer's words: `(encG i).toNat = encJX i` under
`GoodX` (GoodW plus beq +7, srli, bne +4, sb). -/
import Nano.Run.ExprBridge
import Nano.Run.RvEnc
import Nano.Run.JLay
import Nano.Run.StartCode
namespace CallProbe
open Bridge Nano.V2B

def GoodX : J → Prop
  | .beq a b o => a < 32 ∧ b < 32 ∧ (o = 2 ∨ o = 7)
  | .srli rd rs sh => rd < 32 ∧ rs < 32 ∧ sh < 64
  | .bne a b o => a < 32 ∧ b < 32 ∧ o = 4
  | .sb b a off => b < 32 ∧ a < 32 ∧ -2048 ≤ off ∧ off < 2048
  | i => GoodW i

theorem encG_encJX (i : J) (h : GoodX i) : (encG i).toNat = SimW.encJX i := by
  cases i with
  | beq a b o =>
    obtain ⟨h1, h2, ho⟩ := h
    simp only [encG, SimW.encJX]
    rw [g4_beq _ _ _ (by rw [U64.toU_toNat _ (by omega)]; exact h1) (by rw [U64.toU_toNat _ (by omega)]; exact h2),
      U64.toU_toNat _ (by omega), U64.toU_toNat _ (by omega), sI_iu _ (by omega) (by omega)]
  | srli rd rs sh =>
    obtain ⟨h1, h2, h3⟩ := h
    show (encG (.srli rd rs sh)).toNat = SimW.encJ (.srli rd rs sh)
    rfl
  | bne a b o =>
    obtain ⟨h1, h2, rfl⟩ := h
    show (encG (.bne a b 4)).toNat = SimW.encJ (.bne a b 4)
    rfl
  | sb b a off =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    show (encG (.sb b a off)).toNat = SimW.encJ (.sb b a off)
    simp only [encG, SimW.encJ]
    congr 2
  | addi => exact encG_encJ _ h
  | ld => exact encG_encJ _ h
  | sd => exact encG_encJ _ h
  | bgeu => exact encG_encJ _ h
  | bltu => exact encG_encJ _ h
  | jal => exact encG_encJ _ h
  | jalr => exact encG_encJ _ h
  | alu => exact encG_encJ _ h
  | slli => exact encG_encJ _ h
  | lbu => exact encG_encJ _ h
  | blt => exact encG_encJ _ h

end CallProbe
namespace Templates
open CallProbe

theorem startJ_good (S w : Nat) : ∀ i ∈ startJ S w, GoodX i := by
  intro i hi; simp only [startJ, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h <;> subst h <;> simp [GoodX, GoodW]

theorem takeT_lit : takeT 1 25 iniSize = [.ld 6 30 (-8), .alu 2 6 30 6, .ld 7 6 152, .beq 7 0 7, .alu 1 5 6 7, .ld 7 5 0, .sd 7 6 152, .sd 0 5 0, .jal 0 21, .jal 0 0, .addi 5 30 (-8), .addi 6 0 4,
    .slli 6 6 11, .addi 6 6 0, .slli 6 6 11, .addi 6 6 16, .alu 1 6 6 30, .bgeu 31 6 2, .jal 0 (-42), .addi 7 0 1024, .slli 7 7 11, .addi 7 7 0, .sd 7 5 8,
    .ld 7 5 0, .alu 1 7 7 6, .alu 2 7 7 30, .sd 0 5 0, .addi 30 6 0, .sd 7 30 (-8), .addi 31 31 (-8), .bgeu 31 30 2, .jal 0 (-55), .sd 5 31 0, .jalr 0 1] := by with_unfolding_all rfl

theorem stubT_good : ∀ i ∈ stubT, GoodX i := by
  simp [stubT, giveT, takeT_lit, initT, GoodX, GoodW]

theorem stubJ_good (S : Nat) : ∀ i ∈ stubJ S, GoodX i := by
  intro i hi; rcases List.mem_cons.1 hi with h | h
  · subst h; simp [GoodX, GoodW]
  · exact stubT_good i h

end Templates
