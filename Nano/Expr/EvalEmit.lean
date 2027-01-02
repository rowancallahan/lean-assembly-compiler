/- Nano/Expr/EvalEmit: one-step lemmas about the executable evaluator `evalX`.  Imported by no other module.
`VR v ws`: the evaluator's structured value `v` stands for Sem's flat slot words `ws` (a pair is the concatenation;
a byte list is a buffer whose words' low bytes are the bytes, as Sem's `put` keeps the word and the output keeps the
low byte; a Nat is a word, as Sem's fuel). Target, per node `e` and def table:
  emit cx bs exp e = (x, _) ∧ EnvR bs env venv ∧ ev cx' e env = .ok (.inl ws) → ∃ f v, evalX P f venv x = some v ∧ VR v ws
That target is NOT proved for `evalX`.  This file has four cases: `const_case`, `bin_case` (ops 1..10, `OpTab.OpOk`),
`loc_case`, `pair_case`.  The full theorem is proved for the relation `Ev` instead: `eval_emit`
(Nano/Expr/Correct.lean). -/
import Nano.Expr.EvalLeaf
import Nano.Main.Sem
import Nano.Lexer.MainTokWF
import Nano.Main.SemCore
import Nano.Parser.ParSerLen
namespace ExprSpec
open NanoMain ParSpec

inductive VR : V → List W → Prop
  | w (v : UInt64) : VR (.w v) [.w v]
  | n (k : Nat) (u : UInt64) : u.toNat = k → VR (.n k) [.w u]
  | b (l : List UInt64) : VR (.b l) [.b l]
  | l (o : List UInt8) (ws : List UInt64) : ws.map UInt64.toUInt8 = o → VR (.l o) [.b ws]
  | p {a b : V} {xs ys : List W} : VR a xs → VR b ys → VR (.p a b) (xs ++ ys)

/-- the const case: Sem's value and the emitted literal's value are related -/
theorem const_case (cx : Ctx) (env : List W) (P : Prog) (f : Nat) (venv : List V) (v : UInt64) :
    ev cx (.const v) env = .ok (.inl [.w v]) ∧ evalX P (f + 1) venv (lit .uw v.toNat) = some (.w v) ∧
      VR (.w v) [.w v] := by
  refine ⟨by simp [ev], eval_lit_uw P f venv v, .w v⟩

/-- the bin case: an emitted operator application evaluates to Sem's `binop` (ops 1..10; the parser makes
1..7 today) -/
theorem bin_case (P : Prog) (f : Nat) (venv : List V) (op : Nat) (a b : X) (x y z : UInt64)
    (hop : OpTab.OpOk op) (ha : evalX P f venv a = some (.w x)) (hb : evalX P f venv b = some (.w y))
    (hz : binop op x y = .ok z) : evalX P (f + 1) venv (binX op a b) = some (.w z) := by
  op_cases hop <;> simp_all [binX, apps, U, evalX, spine, binV, binop]

/-- the loc case: a slot read is the bvar of its binder -/
theorem loc_case (cx : Ctx) (env : List W) (P : Prog) (f : Nat) (venv : List V) (s w i : Nat) (v : V)
    (hs : s + w ≤ env.length) (hv : venv[i]? = some v) (hr : VR v ((env.drop s).take w)) :
    ev cx (.loc s w) env = .ok (.inl ((env.drop s).take w)) ∧ evalX P (f + 1) venv (.bv i) = some v ∧
      VR v ((env.drop s).take w) :=
  ⟨by simp [ev, hs], by simp [evalX, hv], hr⟩


/-- the pair case -/
theorem pair_case (P : Prog) (f : Nat) (venv : List V) (A B a b : X) (va vb : V)
    (ha : evalX P f venv a = some va) (hb : evalX P f venv b = some vb) :
    evalX P (f + 1) venv (apps (.c "Prod.mk" [0, 0]) [A, B, a, b]) = some (.p va vb) := by
  simp [apps, evalX, spine, ha, hb]


end ExprSpec
