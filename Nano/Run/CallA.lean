/- A-variants of the prologue / call lemmas with the REAL position-indexed capacity jumps (Gen emits three different jal offsets
to the stub word `tgt`): `proA`, `pro_runA`.  The statements of Call.lean are unchanged. -/
import Nano.Run.Expr
namespace CallProbe

def proA (tgt q r : Nat) : List J :=
  [.addi 31 31 (-(8 * (r : Int)) - 16), .addi 5 30 2000, .bgeu 31 5 2, .jal 0 ((tgt : Int) - ((q : Int) + 3)), .sd 1 31 (8 * (r : Int) + 8),
    .sd 8 31 (8 * (r : Int)), .addi 8 31 (8 * (r : Int))]

theorem proA_len (tgt q r : Nat) : (proA tgt q r).length = 7 := rfl

/-- the words of the prologue, one by one -/
theorem proA_at {C : List J} {f r tgt : Nat} (hC : At C f (proA tgt f r)) :
    C[f]? = some (.addi 31 31 (-(8 * (r : Int)) - 16)) ∧ C[f + 1]? = some (.addi 5 30 2000) ∧ C[f + 2]? = some (.bgeu 31 5 2) ∧
    C[f + 3]? = some (.jal 0 ((tgt : Int) - ((f : Int) + 3))) ∧ C[f + 4]? = some (.sd 1 31 (8 * (r : Int) + 8)) ∧
    C[f + 5]? = some (.sd 8 31 (8 * (r : Int))) ∧ C[f + 6]? = some (.addi 8 31 (8 * (r : Int))) :=
  ⟨hC 0 (by simp [proA]), hC 1 (by simp [proA]), hC 2 (by simp [proA]), hC 3 (by simp [proA]), hC 4 (by simp [proA]), hC 5 (by simp [proA]), hC 6 (by simp [proA])⟩

/-- the prologue's states: after the first word (t6 down), after the second (t0 = t5 + 2000), after each store, at the end -/
def proS0 (s : St) (r : Nat) : St := ⟨upd s.x 31 (UInt64.ofNat ((s.x 31).toNat - 16 - 8 * r)), s.m, s.b, s.ly⟩
def proS (s : St) (r : Nat) : St := { proS0 s r with x := upd (proS0 s r).x 5 (UInt64.ofNat ((s.x 30).toNat + 2000)) }
def proS1 (s : St) (r : Nat) : St := { proS s r with m := upd s.m ((s.x 31).toNat - 8) (s.x 1) }
def proS2 (s : St) (r : Nat) : St := { proS s r with m := upd (upd s.m ((s.x 31).toNat - 8) (s.x 1)) ((s.x 31).toNat - 16) (s.x 8) }
def proS3 (s : St) (r : Nat) : St := { proS2 s r with x := upd (proS s r).x 8 (UInt64.ofNat ((s.x 31).toNat - 16)) }

theorem proS0_31 (s : St) (r : Nat) : ((proS0 s r).x 31).toNat = (s.x 31).toNat - 16 - 8 * r := by
  have := (s.x 31).toNat_lt
  simp [proS0, upd_same]; omega
theorem proS0_30 (s : St) (r : Nat) : (proS0 s r).x 30 = s.x 30 := by simp [proS0, upd]
theorem proS_31 (s : St) (r : Nat) : ((proS s r).x 31).toNat = (s.x 31).toNat - 16 - 8 * r := by
  have e : (proS s r).x 31 = (proS0 s r).x 31 := by simp only [proS]; exact upd_other _ _ (by decide)
  rw [e]; exact proS0_31 s r
theorem proS_5 (s : St) (r : Nat) (h : (s.x 30).toNat < 2 ^ 63) : ((proS s r).x 5).toNat = (s.x 30).toNat + 2000 := by
  simp [proS, upd_same]; omega
theorem proS_x (s : St) (r : Nat) {i : Nat} (h : i ≠ 31) (h5 : i ≠ 5) : (proS s r).x i = s.x i := by simp [proS, proS0, upd, h, h5]

theorem pro_s0 {C : List J} {f r tgt : Nat} {s : St} (hC : At C f (proA tgt f r)) (h : 16 + 8 * r ≤ (s.x 31).toNat) :
    step C (f, s) = some (f + 1, proS0 s r) := by
  have e : ea (s.x 31) (-(8 * (r : Int)) - 16) = (s.x 31).toNat - 16 - 8 * r := by unfold ea; omega
  simp [step, (proA_at hC).1, wr, e, proS0]

theorem pro_s5 {C : List J} {f r tgt : Nat} {s : St} (hC : At C f (proA tgt f r)) :
    step C (f + 1, proS0 s r) = some (f + 2, proS s r) := by
  have e : ea ((proS0 s r).x 30) 2000 = (s.x 30).toNat + 2000 := by unfold ea; simp [proS0, upd]; omega
  simp only [step, (proA_at hC).2.1, e, wr, show (5 : Nat) ≠ 0 by decide, ite_false, proS]

theorem pro_s1 {C : List J} {f r tgt : Nat} {s : St} (hC : At C f (proA tgt f r)) (h63 : (s.x 30).toNat < 2 ^ 63) (h : (s.x 30).toNat + 2000 ≤ (s.x 31).toNat - 16 - 8 * r) :
    step C (f + 2, proS s r) = some (f + 4, proS s r) := by
  have h' : ((proS s r).x 5).toNat ≤ ((proS s r).x 31).toNat := by rw [proS_5 s r h63, proS_31]; exact h
  simp only [step, (proA_at hC).2.2.1, h', ite_true]
  congr 2

theorem pro_run3 {C : List J} {f r tgt : Nat} {s : St} (hC : At C f (proA tgt f r)) (h : 16 + 8 * r ≤ (s.x 31).toNat) :
    step C (f + 4, proS s r) = some (f + 5, proS1 s r) ∧ step C (f + 5, proS1 s r) = some (f + 6, proS2 s r) ∧
    step C (f + 6, proS2 s r) = some (f + 7, proS3 s r) := by
  obtain ⟨-, -, -, -, h3, h4, h5⟩ := proA_at hC
  have e8 : ea ((proS s r).x 31) (8 * (r : Int) + 8) = (s.x 31).toNat - 8 := by unfold ea; rw [proS_31]; omega
  have e0 : ea ((proS s r).x 31) (8 * (r : Int)) = (s.x 31).toNat - 16 := by unfold ea; rw [proS_31]; omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [step, h3, e8, proS_x s r (show 1 ≠ 31 by decide) (by decide), proS1]; rfl
  · simp only [step, h4, proS1, e0, proS_x s r (show 8 ≠ 31 by decide) (by decide), proS2]
  · simp only [step, h5, proS2, e0, proS3, wr, show (8 : Nat) ≠ 0 by decide, ite_false]

theorem pro_runA {C : List J} {f r tgt : Nat} {s : St} (hC : At C f (proA tgt f r)) (hlt : (s.x 31).toNat < 2 ^ 63)
    (hh : (s.x 30).toNat + 2016 + 8 * r ≤ (s.x 31).toNat) :
    run C 6 (f, s) = some (f + 7, proS3 s r) ∧
      ((proS3 s r).x 31).toNat = (s.x 31).toNat - 16 - 8 * r ∧ ((proS3 s r).x 8).toNat = (s.x 31).toNat - 16 ∧
      (∀ i, i ≠ 31 → i ≠ 8 → i ≠ 5 → (proS3 s r).x i = s.x i) ∧
      (proS3 s r).m = upd (upd s.m ((s.x 31).toNat - 8) (s.x 1)) ((s.x 31).toNat - 16) (s.x 8) := by
  obtain ⟨a3, a4, a5⟩ := pro_run3 hC (s := s) (by omega)
  refine ⟨by simp only [run, pro_s0 hC (s := s) (by omega), pro_s5 hC (s := s), pro_s1 hC (s := s) (by omega) (by omega), a3, a4, a5, Option.bind_some], ?_, ?_, ?_, rfl⟩
  · have e : (proS3 s r).x 31 = (proS s r).x 31 := by simp only [proS3]; exact upd_other _ _ (by decide)
    rw [e, proS_31]
  · have e : (proS3 s r).x 8 = UInt64.ofNat ((s.x 31).toNat - 16) := by simp only [proS3]; exact upd_same _ _ _
    rw [e]; simp; omega
  · intro i h1 h2 h5
    have e : (proS3 s r).x i = (proS s r).x i := by simp only [proS3]; exact upd_other _ _ h2
    rw [e, proS_x s r h1 h5]

end CallProbe
