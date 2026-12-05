import Apc.Src.Arr2Code
import Nano.Base.Compiler.BLang
namespace Proven.Mach.Riscv
def toMB : Proven.BExp → Mach.BExp
  | .var i => .var i
  | .const c => .const c
  | .bin op a b => .bin op (toMB a) (toMB b)
  | .ite c a b => .ite (toMB c) (toMB a) (toMB b)

def toMS : Proven.BStmt → Mach.BStmt
  | .assign v e => .assign v (toMB e)
  | .load v b i => .load v b (toMB i)
  | .store b i e => .store b (toMB i) (toMB e)
  | .seq p q => .seq (toMS p) (toMS q)
  | .loop c b => .loop (toMB c) (toMS b)
  | .mop m v a b => .mop m v (toMB a) (toMB b)

def toMSt (σ : Proven.BState) : Mach.BState := ⟨σ.env, σ.heap, []⟩

theorem denote_toMB (env : Nat → BitVec 64) : ∀ e : Proven.BExp, (toMB e).denote env = e.denote env
  | .var _ => rfl
  | .const _ => rfl
  | .bin op a b => by simp only [toMB, Mach.BExp.denote, Proven.BExp.denote, denote_toMB env a, denote_toMB env b]
  | .ite c a b => by
    simp only [toMB, Mach.BExp.denote, Proven.BExp.denote, denote_toMB env c, denote_toMB env a, denote_toMB env b]

theorem depth_toMB : ∀ e : Proven.BExp, (toMB e).depth = e.depth
  | .var _ => rfl
  | .const _ => rfl
  | .bin _ a b => by simp only [toMB, Mach.BExp.depth, Proven.BExp.depth, depth_toMB a, depth_toMB b]
  | .ite c a b => by simp only [toMB, Mach.BExp.depth, Proven.BExp.depth, depth_toMB c, depth_toMB a, depth_toMB b]

theorem vlt_toMB {m : Nat} : ∀ {e : Proven.BExp}, e.vlt m → (toMB e).vlt m
  | .var _, h => h
  | .const _, _ => trivial
  | .bin _ a b, h => ⟨vlt_toMB h.1, vlt_toMB h.2⟩
  | .ite c a b, h => ⟨vlt_toMB h.1, vlt_toMB h.2.1, vlt_toMB h.2.2⟩

theorem exec_toM {p : Proven.BStmt} {σ σ' : Proven.BState} (h : Proven.BExec p σ σ') :
    Mach.BExec (toMS p) (toMSt σ) (toMSt σ') := by
  induction h with
  | @assign v e σ =>
    have := Mach.BExec.assign (v := v) (e := toMB e) (σ := toMSt σ)
    rw [denote_toMB] at this; exact this
  | @load v b i σ hb hi =>
    have := Mach.BExec.load (v := v) (i := toMB i) (σ := toMSt σ) hb (by show _ < _; rw [denote_toMB]; exact hi)
    simp only [denote_toMB] at this; exact this
  | @store b i e σ hb hi =>
    have := Mach.BExec.store (e := toMB e) (i := toMB i) (σ := toMSt σ) hb (by show _ < _; rw [denote_toMB]; exact hi)
    simp only [denote_toMB] at this; exact this
  | seq _ _ ih1 ih2 => exact .seq ih1 ih2
  | loopF hc => exact .loopF (by show _ = _; rw [denote_toMB]; exact hc)
  | loopT hc _ _ ih1 ih2 => exact .loopT (by show _ ≠ _; rw [denote_toMB]; exact hc) ih1 ih2
  | @mop m v a b σ =>
    have := Mach.BExec.mop (m := m) (v := v) (a := toMB a) (b := toMB b) (σ := toMSt σ)
    simp only [denote_toMB] at this; exact this

end Proven.Mach.Riscv
