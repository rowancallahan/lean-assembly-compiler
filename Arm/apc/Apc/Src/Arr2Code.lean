import Spec.ArrCode
import Nano.Base.Compiler.MOp
namespace Proven
/-! ## Expressions over variables `Nat` (the same operators as `Exp`) -/

inductive BExp where
  | var (i : Nat)
  | const (c : BitVec 64)
  | bin (op : Op) (a b : BExp)
  /-- `ite c a b` is `a` if `c ≠ 0`, else `b` (both are evaluated) -/
  | ite (c a b : BExp)
  deriving Repr

abbrev BEnv := Nat → BitVec 64

def BExp.denote (env : BEnv) : BExp → BitVec 64
  | .var i => env i
  | .const c => c
  | .bin op a b => op.eval (a.denote env) (b.denote env)
  | .ite c a b => if c.denote env = 0 then b.denote env else a.denote env

def BExp.depth : BExp → Nat
  | .var _ | .const _ => 0
  | .bin _ a b => max a.depth (b.depth + 1)
  | .ite c a b => max c.depth (max (a.depth + 1) (b.depth + 2))

/-- every variable is `< m` -/
def BExp.vlt (m : Nat) : BExp → Prop
  | .var i => i < m
  | .const _ => True
  | .bin _ a b => a.vlt m ∧ b.vlt m
  | .ite c a b => c.vlt m ∧ a.vlt m ∧ b.vlt m

/-! ## Statements -/

structure BState where
  env : BEnv
  heap : Heap

def BEnv.set (σ : BEnv) (v : Nat) (x : BitVec 64) : BEnv := fun i => if i = v then x else σ i

inductive BStmt where
  | assign (v : Nat) (e : BExp)
  /-- `v := block b [i]` (zero-extended byte) -/
  | load (v : Nat) (b : Nat) (i : BExp)
  /-- `block b [i] := low byte of e` -/
  | store (b : Nat) (i e : BExp)
  | seq (p q : BStmt)
  /-- `while c ≠ 0 do body` -/
  | loop (c : BExp) (body : BStmt)
  /-- `v := m.eval a b` (multiply / divide, NOTES section 22; only the optimising back end compiles it: `wf` is
  `False`, the words of `compileB` empty) -/
  | mop (m : Mach.MOp) (v : Nat) (a b : BExp)

/-- big-step semantics; an out-of-bounds load or store has no derivation -/
inductive BExec : BStmt → BState → BState → Prop
  | assign {v e σ} : BExec (.assign v e) σ ⟨σ.env.set v (e.denote σ.env), σ.heap⟩
  | load {v b i σ} (hb : b < σ.heap.length) (hi : (i.denote σ.env).toNat < σ.heap[b].length) :
      BExec (.load v b i) σ ⟨σ.env.set v (σ.heap[b][(i.denote σ.env).toNat].setWidth 64), σ.heap⟩
  | store {b i e σ} (hb : b < σ.heap.length) (hi : (i.denote σ.env).toNat < σ.heap[b].length) :
      BExec (.store b i e) σ
        ⟨σ.env, σ.heap.set b (σ.heap[b].set (i.denote σ.env).toNat ((e.denote σ.env).setWidth 8))⟩
  | seq {p q σ σ₁ σ₂} : BExec p σ σ₁ → BExec q σ₁ σ₂ → BExec (.seq p q) σ σ₂
  | loopF {c b σ} : c.denote σ.env = 0 → BExec (.loop c b) σ σ
  | loopT {c b σ σ₁ σ₂} : c.denote σ.env ≠ 0 → BExec b σ σ₁ → BExec (.loop c b) σ₁ σ₂ →
      BExec (.loop c b) σ σ₂
  | mop {m v a b σ} : BExec (.mop m v a b) σ ⟨σ.env.set v (m.eval (a.denote σ.env) (b.denote σ.env)), σ.heap⟩

end Proven
