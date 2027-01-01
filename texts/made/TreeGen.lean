-- SPDX-License-Identifier: GPL-2.0-only
import TreeData
import GenSteps
import Lean
/-! `Made.t_e70 : C.e70 a C.g_999 = es` for the text's words `a`: the main loop of the generator in pieces of `$STEP` steps (default 25), one theorem each, with the state after each written out. The states are computed here and not trusted. -/
set_option autoImplicit false
namespace Made
open C Lean Elab Command

def r0 : Buf := bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush bnew 1) 0) 0) 0) 0) 0) 0) 0) 0) g_999

instance : ToExpr GS := ⟨fun s => mkApp5 (mkConst ``GS.mk) (toExpr s.r) (toExpr s.o) (toExpr s.k) (toExpr s.t) (toExpr s.f), mkConst ``GS⟩

unsafe def statesImpl (x : Buf) (step : Nat) : List GS × Buf × Buf × Buf × UInt64 := Id.run do
  let (_, w) := g53 x
  let mut s : GS := ⟨r0, g34 bnew, bnew, bnew, bnew⟩
  let mut l := [s]
  for _ in [0:100000] do
    if g55 x s.r s.o == 1 then break
    s := gIter x step s
    l := s :: l
  let (r1, o) := g56 s.r s.o s.t
  (l.reverse, r1, o, x, w)
@[implemented_by statesImpl] opaque states (x : Buf) (step : Nat) : List GS × Buf × Buf × Buf × UInt64

def addC (n : Name) (t v : Expr) : CommandElabM Unit :=
  liftCoreM <| addAndCompile <| .defnDecl { name := `Made ++ n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }

run_cmd do
  let step := (((← (IO.getEnv "STEP" : IO _)).bind String.toNat?).getD 25)
  let (l, r1, _, _, w) := states a step
  let buf := toTypeExpr (List UInt64)
  addC `r1 buf (toExpr r1)
  addC `wd (mkConst ``UInt64) (toExpr w)
  let s (i : Nat) := mkIdent (`Made ++ Name.mkSimple s!"s{i}")
  let c (i : Nat) := mkIdent (Name.mkSimple s!"c{i}")
  let mut m := 0
  for st in l do
    addC (Name.mkSimple s!"s{m}") (mkConst ``GS) (toExpr st)
    m := m + 1
  let n := l.length - 1
  for i in [0:n] do
    elabCommand (← `(theorem $(c i) : gIter a $(quote step) $(s i) = $(s (i + 1)) := by decide +kernel))
  -- the pieces joined, one after the other
  let j (i : Nat) := mkIdent (Name.mkSimple s!"j{i}")
  elabCommand (← `(theorem $(j 0) : gIter a 0 $(s 0) = $(s 0) := rfl))
  for i in [0:n] do
    elabCommand (← `(theorem $(j (i + 1)) : gIter a ($(quote (i * step)) + $(quote step)) $(s 0) = $(s (i + 1)) := by
      rw [gIter_add, show gIter a $(quote (i * step)) $(s 0) = $(s i) from $(j i)]; exact $(c i)))
  elabCommand (← `(theorem $(mkIdent `pieces) : gIter a ($(quote n) * $(quote step)) $(s 0) = $(s n) := by
    rw [show $(quote n) * $(quote step) = $(quote ((n - 1) * step)) + $(quote step) from rfl]; exact $(j n)))
  elabCommand (← `(theorem $(mkIdent `run) (fuel : Nat) (h : fuel = 16777216) : C.g39 fuel a ($(s 0)).r ($(s 0)).o ($(s 0)).k ($(s 0)).t ($(s 0)).f = ($(mkIdent `Made.r1), es) :=
    g39_ends a fuel ($(quote n) * $(quote step)) $(s 0) $(s n) ($(mkIdent `Made.r1), es) (by rw [h]; decide) $(mkIdent `pieces) (by decide +kernel) (by decide +kernel)))
  elabCommand (← `(theorem $(mkIdent `start) : $(s 0) = ⟨r0, C.g34 bnew, bnew, bnew, bnew⟩ := by decide +kernel))
  logInfo m!"pieces: {n} of {step} steps"

theorem t_e70_at (fuel : Nat) (h : fuel = 16777216) : e70At fuel a C.g_999 = es := by
  refine e70_of fuel a C.g_999 wd r1 es (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have q := run fuel h
  rw [start] at q
  exact q
theorem t_e70 : C.e70 a C.g_999 = es := (e70_at a C.g_999).trans (t_e70_at _ rfl)
theorem t_e72 : (C.e72 16777216 es 0 == 0) = false := by
  have len : es.length < 16777216 := by decide +kernel
  have small : ∀ v ∈ es, ¬ 4294967295 < v := by
    have q : es.all (fun v => decide (¬ 4294967295 < v)) = true := by decide +kernel
    intro v hv; exact of_decide_eq_true (List.all_eq_true.1 q v hv)
  have q := e72_of es (by omega) small 16777216 0 (by omega) (Nat.zero_le _)
  rw [show (0 : Nat).toUInt64 = 0 from rfl] at q; rw [q]; rfl
end Made
