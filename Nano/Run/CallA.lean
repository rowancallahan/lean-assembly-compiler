/- A-variants of the prologue / call lemmas with the REAL position-indexed capacity jumps (Gen emits three different jal offsets
to the stub word `tgt`): `proA`, `pro_runA`.  The statements of Call.lean are unchanged. -/
import Nano.Run.Expr
namespace CallProbe

def proA (tgt q r : Nat) : List J :=
  [.addi 31 31 (-(8 * (r : Int)) - 16), .bgeu 31 30 2, .jal 0 ((tgt : Int) - ((q : Int) + 2)), .sd 1 31 (8 * (r : Int) + 8),
    .sd 8 31 (8 * (r : Int)), .addi 8 31 (8 * (r : Int))]

theorem proA_len (tgt q r : Nat) : (proA tgt q r).length = 6 := rfl

/-- the words of the prologue, one by one -/
theorem proA_at {C : List J} {f r tgt : Nat} (hC : At C f (proA tgt f r)) :
    C[f]? = some (.addi 31 31 (-(8 * (r : Int)) - 16)) ∧ C[f + 1]? = some (.bgeu 31 30 2) ∧
    C[f + 2]? = some (.jal 0 ((tgt : Int) - ((f : Int) + 2))) ∧ C[f + 3]? = some (.sd 1 31 (8 * (r : Int) + 8)) ∧
    C[f + 4]? = some (.sd 8 31 (8 * (r : Int))) ∧ C[f + 5]? = some (.addi 8 31 (8 * (r : Int))) :=
  ⟨hC 0 (by simp [proA]), hC 1 (by simp [proA]), hC 2 (by simp [proA]), hC 3 (by simp [proA]), hC 4 (by simp [proA]), hC 5 (by simp [proA])⟩

/-- the prologue's states: after the first word (t6 down), after each store, at the end -/
def proS (s : St) (r : Nat) : St := ⟨upd s.x 31 (UInt64.ofNat ((s.x 31).toNat - 16 - 8 * r)), s.m, s.b, s.ly⟩
def proS1 (s : St) (r : Nat) : St := { proS s r with m := upd s.m ((s.x 31).toNat - 8) (s.x 1) }
def proS2 (s : St) (r : Nat) : St := { proS s r with m := upd (upd s.m ((s.x 31).toNat - 8) (s.x 1)) ((s.x 31).toNat - 16) (s.x 8) }
def proS3 (s : St) (r : Nat) : St := { proS2 s r with x := upd (proS s r).x 8 (UInt64.ofNat ((s.x 31).toNat - 16)) }

theorem proS_31 (s : St) (r : Nat) : ((proS s r).x 31).toNat = (s.x 31).toNat - 16 - 8 * r := by
  have := (s.x 31).toNat_lt
  simp [proS, upd_same]; omega
theorem proS_x (s : St) (r : Nat) {i : Nat} (h : i ≠ 31) : (proS s r).x i = s.x i := by simp [proS, upd, h]

theorem pro_s0 {C : List J} {f r tgt : Nat} {s : St} (hC : At C f (proA tgt f r)) (h : 16 + 8 * r ≤ (s.x 31).toNat) :
    step C (f, s) = some (f + 1, proS s r) := by
  have e : ea (s.x 31) (-(8 * (r : Int)) - 16) = (s.x 31).toNat - 16 - 8 * r := by unfold ea; omega
  simp [step, (proA_at hC).1, wr, e, proS]

theorem pro_s1 {C : List J} {f r tgt : Nat} {s : St} (hC : At C f (proA tgt f r)) (h : (s.x 30).toNat ≤ (s.x 31).toNat - 16 - 8 * r) :
    step C (f + 1, proS s r) = some (f + 3, proS s r) := by
  have h' : (s.x 30).toNat ≤ ((proS s r).x 31).toNat := by rw [proS_31]; exact h
  simp only [step, (proA_at hC).2.1, proS_x s r (show 30 ≠ 31 by decide), h', ite_true]
  congr 2

theorem pro_run3 {C : List J} {f r tgt : Nat} {s : St} (hC : At C f (proA tgt f r)) (h : 16 + 8 * r ≤ (s.x 31).toNat) :
    step C (f + 3, proS s r) = some (f + 4, proS1 s r) ∧ step C (f + 4, proS1 s r) = some (f + 5, proS2 s r) ∧
    step C (f + 5, proS2 s r) = some (f + 6, proS3 s r) := by
  obtain ⟨-, -, -, h3, h4, h5⟩ := proA_at hC
  have e8 : ea ((proS s r).x 31) (8 * (r : Int) + 8) = (s.x 31).toNat - 8 := by unfold ea; rw [proS_31]; omega
  have e0 : ea ((proS s r).x 31) (8 * (r : Int)) = (s.x 31).toNat - 16 := by unfold ea; rw [proS_31]; omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [step, h3, e8, proS_x s r (show 1 ≠ 31 by decide), proS1]; rfl
  · simp only [step, h4, proS1, e0, proS_x s r (show 8 ≠ 31 by decide), proS2]
  · simp only [step, h5, proS2, e0, proS3, wr, show (8 : Nat) ≠ 0 by decide, ite_false]

theorem pro_runA {C : List J} {f r tgt : Nat} {s : St} (hC : At C f (proA tgt f r)) (hlt : (s.x 31).toNat < 2 ^ 63)
    (hh : (s.x 30).toNat + 16 + 8 * r ≤ (s.x 31).toNat) :
    run C 5 (f, s) = some (f + 6, proS3 s r) ∧
      ((proS3 s r).x 31).toNat = (s.x 31).toNat - 16 - 8 * r ∧ ((proS3 s r).x 8).toNat = (s.x 31).toNat - 16 ∧
      (∀ i, i ≠ 31 → i ≠ 8 → (proS3 s r).x i = s.x i) ∧
      (proS3 s r).m = upd (upd s.m ((s.x 31).toNat - 8) (s.x 1)) ((s.x 31).toNat - 16) (s.x 8) := by
  obtain ⟨a3, a4, a5⟩ := pro_run3 hC (s := s) (by omega)
  refine ⟨by simp only [run, pro_s0 hC (s := s) (by omega), pro_s1 hC (s := s) (by omega), a3, a4, a5, Option.bind_some], ?_, ?_, ?_, rfl⟩
  · have e : (proS3 s r).x 31 = (proS s r).x 31 := by simp only [proS3]; exact upd_other _ _ (by decide)
    rw [e, proS_31]
  · have e : (proS3 s r).x 8 = UInt64.ofNat ((s.x 31).toNat - 16) := by simp only [proS3]; exact upd_same _ _ _
    rw [e]; simp; omega
  · intro i h1 h2
    have e : (proS3 s r).x i = (proS s r).x i := by simp only [proS3]; exact upd_other _ _ h2
    rw [e, proS_x s r h1]

end CallProbe
