/- Nano/Run/StarRules: **one rule for each instruction** (`SStarX.ld` ..): from the rest of a run to the run with this instruction in front.  Used for the allocator's routines
(AllocRun) and for routines written by hand (HandRules), from the first instruction to the last. -/
import Nano.Run.SafeRun
namespace Templates
open CallProbe SimW SafeRun

/-- register d := v / word a := v -/
def put (s : St) (d : Nat) (v : UInt64) : St := ⟨CallProbe.upd s.x d v, s.m, s.b, s.ly⟩
def poke (s : St) (a : Nat) (v : UInt64) : St := ⟨s.x, CallProbe.upd s.m a v, s.b, s.ly⟩
section
variable (s : St) (d a : Nat) (v : UInt64)
@[simp] theorem put_x (r : Nat) : (put s d v).x r = if r = d then v else s.x r := rfl
@[simp] theorem put_m : (put s d v).m = s.m := rfl
@[simp] theorem put_b : (put s d v).b = s.b := rfl
@[simp] theorem put_ly : (put s d v).ly = s.ly := rfl
@[simp] theorem poke_x : (poke s a v).x = s.x := rfl
@[simp] theorem poke_m (c : Nat) : (poke s a v).m c = if c = a then v else s.m c := rfl
@[simp] theorem poke_b : (poke s a v).b = s.b := rfl
@[simp] theorem poke_ly : (poke s a v).ly = s.ly := rfl
end

theorem put_put (s : St) (d : Nat) (a b : UInt64) : put (put s d a) d b = put s d b := by
  simp only [put, St.mk.injEq, and_true]; funext r; simp only [CallProbe.upd]; split <;> rfl
theorem wr_put {s : St} {d : Nat} {v : UInt64} (h : 0 < d) : CallProbe.wr s d v = put s d v := by unfold CallProbe.wr; rw [ite_eq_right (by omega)]; rfl

/-! ## one rule per instruction: from the rest of the run to the run with this instruction in front -/
section
variable {KL : LayW} {C : List J} {pc : Nat} {s : St} {z : Nat × St}

theorem SStarX.ld {d a : Nat} {off : Int} (hC : C[pc]? = some (.ld d a off)) (e : Nat) (he : ((s.x a).toNat : Int) + off = e) (hw : wok KL e)
    (hk : (0 < d ∧ d < 32 ∧ a < 32 ∧ -2048 ≤ off ∧ off < 2048)) (hr : SStarX KL C (pc + 1, put s d (s.m e)) z) : SStarX KL C (pc, s) z := by
  have he' : ea (s.x a) off = e := by unfold ea; omega
  refine .head (by simp only [SafeX, hC, he']; exact ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2, by omega, hw⟩) ?_ hr
  simp only [step, hC, he', wr_put hk.1]

theorem SStarX.sd {b a : Nat} {off : Int} (hC : C[pc]? = some (.sd b a off)) (e : Nat) (he : ((s.x a).toNat : Int) + off = e) (hw : wok KL e)
    (hk : (b < 32 ∧ a < 32 ∧ -2048 ≤ off ∧ off < 2048)) (hr : SStarX KL C (pc + 1, poke s e (s.x b)) z) : SStarX KL C (pc, s) z := by
  have he' : ea (s.x a) off = e := by unfold ea; omega
  refine .head (by simp only [SafeX, hC, he']; exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, by omega, hw⟩) ?_ hr
  simp only [step, hC, he']; rfl

theorem SStarX.addi {d a : Nat} {i : Int} (hC : C[pc]? = some (.addi d a i)) (e : Nat) (he : ((s.x a).toNat : Int) + i = e) (h64 : e < 2 ^ 64)
    (hk : (0 < d ∧ d < 32 ∧ a < 32 ∧ -2048 ≤ i ∧ i < 2048)) (hr : SStarX KL C (pc + 1, put s d (UInt64.ofNat e)) z) : SStarX KL C (pc, s) z := by
  have he' : ea (s.x a) i = e := by unfold ea; omega
  refine .head (by simp only [SafeX, hC]; exact ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2, by omega, by omega⟩) ?_ hr
  simp only [step, hC, he', wr_put hk.1]

theorem SStarX.alu {op d a b : Nat} (hC : C[pc]? = some (.alu op d a b)) (hk : (0 < d ∧ d < 32 ∧ a < 32 ∧ b < 32 ∧ OpTab.OpOk op))
    (hr : SStarX KL C (pc + 1, put s d (aluf op (s.x a) (s.x b))) z) : SStarX KL C (pc, s) z := by
  refine .head (by simp only [SafeX, hC]; exact ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2, by omega⟩) ?_ hr
  simp only [step, hC, wr_put hk.1]

theorem SStarX.slli {d a sh : Nat} (hC : C[pc]? = some (.slli d a sh)) (hk : (0 < d ∧ d < 32 ∧ a < 32 ∧ sh < 64))
    (hr : SStarX KL C (pc + 1, put s d (s.x a <<< sh.toUInt64)) z) : SStarX KL C (pc, s) z := by
  refine .head (by simp only [SafeX, hC]; exact ⟨hk.2.1, hk.2.2.1, hk.2.2.2⟩) ?_ hr
  simp only [step, hC, wr_put hk.1]

/-- a jump inside the code (or to the stubs) -/
theorem SStarX.jmp {off : Int} (hC : C[pc]? = some (.jal 0 off)) (e : Nat) (he : (pc : Int) + off = e) (hk : e < C.length ∧ C.length < 2 ^ 18) (hr : SStarX KL C (e, s) z) :
    SStarX KL C (pc, s) z := by
  have hp := (List.getElem?_eq_some_iff.1 hC).1
  refine .head (by simp only [SafeX, hC]; omega) ?_ hr
  simp only [step, hC, CallProbe.wr, ite_true]; rw [show ((pc : Int) + off).toNat = e by omega]

/-- `beq a b off`: if a = b, `off` instructions on, else the next one (to compare with 0 write it `beq a 0`: x86-64 has no x0, so the first register of a branch must be another one) -/
theorem SStarX.beq {a b : Nat} {off : Nat} (hC : C[pc]? = some (.beq a b off)) (hk : a < 32 ∧ b < 32 ∧ (off = 2 ∨ off = 7))
    (h1 : s.x a = s.x b → SStarX KL C (pc + off, s) z) (h2 : s.x a ≠ s.x b → SStarX KL C (pc + 1, s) z) : SStarX KL C (pc, s) z := by
  have hs : SafeX KL C (pc, s) := by simp only [SafeX, hC]; omega
  by_cases h : s.x a = s.x b
  · refine .head hs ?_ (h1 h)
    simp only [step, hC, h, ite_true]; congr 2
  · refine .head hs ?_ (h2 h)
    simp only [step, hC, h, ite_false]
/-- `bgeu a b off`: if b ≤ a, `off` instructions on, else the next one -/
theorem SStarX.bgeu {a b : Nat} {off : Nat} (hC : C[pc]? = some (.bgeu a b off)) (hk : a < 32 ∧ b < 32 ∧ (off = 2 ∨ off = 3 ∨ off = 4))
    (h1 : (s.x b).toNat ≤ (s.x a).toNat → SStarX KL C (pc + off, s) z) (h2 : (s.x a).toNat < (s.x b).toNat → SStarX KL C (pc + 1, s) z) : SStarX KL C (pc, s) z := by
  have hs : SafeX KL C (pc, s) := by simp only [SafeX, hC]; omega
  by_cases h : (s.x b).toNat ≤ (s.x a).toNat
  · refine .head hs ?_ (h1 h)
    simp only [step, hC, h, ite_true]; congr 2
  · refine .head hs ?_ (h2 (by omega))
    simp only [step, hC, h, ite_false]

/-- `bltu a b 2`: if a < b, 2 instructions on, else the next one -/
theorem SStarX.bltu {a b : Nat} (hC : C[pc]? = some (.bltu a b 2)) (hk : a < 32 ∧ b < 32)
    (h1 : (s.x a).toNat < (s.x b).toNat → SStarX KL C (pc + 2, s) z) (h2 : (s.x b).toNat ≤ (s.x a).toNat → SStarX KL C (pc + 1, s) z) : SStarX KL C (pc, s) z := by
  have hs : SafeX KL C (pc, s) := by simp only [SafeX, hC]; exact ⟨hk.1, hk.2, trivial⟩
  by_cases h : (s.x a).toNat < (s.x b).toNat
  · refine .head hs ?_ (h1 h)
    simp only [step, hC, h, ite_true]; congr 2
  · refine .head hs ?_ (h2 (by omega))
    simp only [step, hC, h, ite_false]

/-- the return -/
theorem SStarX.ret {n : Nat} (hC : C[pc]? = some (.jalr 0 1)) (h1 : s.x 1 = UInt64.ofNat (s.b + s.lo n)) (h64 : s.b + s.lo n < 2 ^ 64) (hb : s.b = KL.base) :
    SStarX KL C (pc, s) (n, s) := by
  have hx : (s.x 1).toNat = s.b + s.lo n := by rw [h1, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h64
  refine .head (by simp only [SafeX, hC]; exact ⟨trivial, by decide, n, by rw [hx, hb]⟩) ?_ (.refl _)
  simp only [step, hC, hx, link_div, CallProbe.wr, ite_true]
end

end Templates
