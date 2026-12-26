/- Machine bridge (Opus box E): multi-word value semantics.  `SemW` = a fragment's semantics (environment, stack
pointer, heap ↦ result words and heap); combinators `one`/`hd1`, `nilS`, `pairS`, `ifS`, `letS` (+ `setW`), the IF head
`ifHeadG`/`cmpJ` with `step_cmp`, and `hrel_sp`.  The fragment contract and its run theorems are the safe ones:
`EVHwS` (EVSDefs.lean), `nilX`/`pairX`/`ifX`/`letX` (EVSComp.lean). -/
import Nano.Run.HeapEV
import Nano.Base.CmpTab
namespace Templates
open CallProbe

abbrev Env := Nat → UInt64
abbrev SemW := Env → Nat → Hp → Option (List UInt64 × Hp)

/-- one word as a list -/
def one (S : Env → Nat → Hp → Option (UInt64 × Hp)) : SemW :=
  fun env sp H => (S env sp H).map fun r => ([r.1], r.2)

/-- the head word of a result (for one-word operands) -/
def hd1 (S : SemW) : Env → Nat → Hp → Option (UInt64 × Hp) :=
  fun env sp H => (S env sp H).bind fun r => match r.1 with | [v] => some (v, r.2) | _ => none

/-! ## the empty fragment and sequencing -/

def nilS : SemW := fun _ _ H => some ([], H)

def pairS (wa : Nat) (SA SB : SemW) : SemW :=
  fun env sp H => (SA env sp H).bind fun r1 => (SB env (sp - 8 * wa) r1.2).bind fun r2 => some (r1.1 ++ r2.1, r2.2)

theorem hrel_sp {hb : Nat} {s : St} {H : Hp} (h : HRel hb s H) : 16 ≤ (s.x 31).toNat := by
  obtain ⟨a, b, c, _⟩ := h; omega

/-! ## IF with multi-word arms -/

/-- a branch of the comparison table as a J instruction -/
def brJ : CmpTab.Br → Nat → Nat → Int → J
  | .beq, a, b, o => .beq a b o
  | .bltu, a, b, o => .bltu a b o
  | .bgeu, a, b, o => .bgeu a b o
  | .blt, a, b, o => .blt a b o
/-- the registers the IF head's branch reads: (x5, x6) = (left, right) operand, exchanged in a `swap` row -/
def cmpR (cmp : Nat) : Nat × Nat := if (CmpTab.row cmp).swap then (6, 5) else (5, 6)
/-- the compare instruction of the IF head: the row's branch (`CmpTab`: cmp 1 = `beq`, cmp 2 = `bltu`, cmp 3 = `blt`
(A2', the signed IF)) -/
def cmpJ (cmp : Nat) : J := brJ (CmpTab.row cmp).br (cmpR cmp).1 (cmpR cmp).2 2
/-- the comparison on the operand values: the row's meaning (cmp 3, the signed compare, is the biased unsigned one,
`J.blt`'s semantics, Nano/Run/SignedCmp.lean) -/
def cmpF (cmp : Nat) (a b : UInt64) : Prop := CmpTab.sem cmp a b = true
instance (cmp : Nat) (a b : UInt64) : Decidable (cmpF cmp a b) := by unfold cmpF; infer_instance
/-- the machine's comparison is Sem's (`SemCore.ev` tests `CmpTab.sem`) -/
theorem cmpF_iff (c : Nat) (x y : UInt64) : cmpF c x y ↔ CmpTab.sem c x y = true := Iff.rfl

def ifHeadG (cmp lt : Nat) : List J := [.ld 6 31 0, .ld 5 31 8, .addi 31 31 16, cmpJ cmp, .jal 0 ((lt : Int) + 2)]

/-- the IF head behind its operands (t0, t1 loaded): the branch over the jump to ELSE -/
def brHd (cmp lt : Nat) : List J := [cmpJ cmp, .jal 0 ((lt : Int) + 2)]
theorem ifHeadG_pop (cmp lt : Nat) : ifHeadG cmp lt = popT 16 ++ brHd cmp lt := rfl

def ifS (cmp : Nat) (SP ST SE : SemW) : SemW :=
  fun env sp H => (SP env sp H).bind fun r => match r.1 with
    | [a, b] => if cmpF cmp a b then ST env sp r.2 else SE env sp r.2
    | _ => none

/-- a table branch steps by its `holds` test -/
theorem step_br {C : List J} {q : Nat} {k : CmpTab.Br} {a b : Nat} {s : St} (hc : C[q]? = some (brJ k a b 2)) :
    step C (q, s) = some (if k.holds (s.x a) (s.x b) then q + 2 else q + 1, s) := by
  cases k <;> simp only [brJ] at hc <;> simp only [step, hc, CmpTab.Br.holds] <;>
    split <;> simp only [Option.some.injEq, Prod.mk.injEq, and_true] <;> omega

theorem step_cmp {C : List J} {q cmp : Nat} {s : St} (hc : C[q]? = some (cmpJ cmp)) :
    step C (q, s) = some (if cmpF cmp (s.x 5) (s.x 6) then q + 2 else q + 1, s) := by
  have e : (CmpTab.row cmp).br.holds (s.x (cmpR cmp).1) (s.x (cmpR cmp).2) ↔ cmpF cmp (s.x 5) (s.x 6) := by
    rw [cmpF, ← CmpTab.taken_iff]; unfold CmpTab.taken cmpR; cases (CmpTab.row cmp).swap <;> exact Iff.rfl
  rw [step_br hc]
  by_cases h : cmpF cmp (s.x 5) (s.x 6)
  · rw [ite_eq_left h, ite_eq_left (e.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun q => h (e.1 q))]

/-! ## LET of width w -/

/-- slots k0 … k0+w−1 get the words of `vs` -/
def setW (env : Env) (k0 w : Nat) (vs : List UInt64) : Env :=
  fun k => if k0 ≤ k ∧ k < k0 + w then vs.getD (k - k0) 0 else env k

def letS (k0 w : Nat) (SV SB : SemW) : SemW :=
  fun env sp H => (SV env sp H).bind fun r => SB (setW env k0 w r.1) sp r.2

end Templates
