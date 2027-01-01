-- SPDX-License-Identifier: GPL-2.0-only
import TreeData
import GenSteps
import TrSteps
import Lean
/-! The states between the pieces, as constants: `s0, s1, ..` of the generator (every `$STEP` steps, default 25), `t0, ..` and `u0, ..` of the translator's two loops (every `$TSTEP`, default 200), `v0, ..` of the width pass (every `$WSTEP`, default 100). Writes the four numbers of pieces to `$COUNTS`. Nothing here is trusted: each piece is proved in a file of its own. -/
set_option autoImplicit false
namespace Made
open C Lean Elab Command

def r0 : Buf := bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush bnew 1) 0) 0) 0) 0) 0) 0) 0) 0) g_999

instance : ToExpr GS := ⟨fun s => mkApp5 (mkConst ``GS.mk) (toExpr s.r) (toExpr s.o) (toExpr s.k) (toExpr s.t) (toExpr s.f), mkConst ``GS⟩
/- the tree itself, as it stands: a piece then does not have to build its states from a list first -/
partial def tE : CS.T → Expr
  | .nil => mkConst ``CS.T.nil
  | .node v l r => mkApp3 (mkConst ``CS.T.node) (toExpr v) (tE l) (tE r)
def sbE (s : CS.SB) : Expr := mkApp2 (mkConst ``CS.SB.mk) (toExpr s.n) (tE s.t)
instance : ToExpr TS := ⟨fun s => mkApp3 (mkConst ``TS.mk) (toExpr s.i) (sbE s.z) (sbE s.o), mkConst ``TS⟩

partial def upto {α : Type} (done : α → Bool) (step : α → α) (s : α) : List α := if done s then [s] else s :: upto done step (step s)

structure All where
  (gs : List GS)
  (r1 : Buf)
  (wd : UInt64)
  (ts us : List TS)
  (ws_ : List (Buf × Buf))
instance : Inhabited All := ⟨⟨[], [], 0, [], [], []⟩⟩

unsafe def allImpl (x es : Buf) (k tk wk : Nat) : All :=
  let gs := upto (fun s => g55 x s.r s.o == 1) (gIter x k) ⟨r0, g34 bnew, bnew, bnew, bnew⟩
  let l := gs.getLastD ⟨[], [], [], [], []⟩
  let c := CS.ofList es
  let n := CS.ssize c
  let ts := upto (fun s => !goes c n s) (iter122 c n tk) ⟨0, CS.spush CS.snew 0, CS.snew⟩
  let z := (ts.getLastD ⟨0, CS.snew, CS.snew⟩).z
  ⟨gs, (g56 l.r l.o l.t).1, (g53 x).2, ts, upto (fun s => !decide (s.i < n)) (iter123 c n z tk) ⟨0, z, CS.snew⟩, upto wStops (wIter x wk) wStart⟩
@[implemented_by allImpl] opaque all (x es : Buf) (k tk wk : Nat) : All

def addC (n : String) (t v : Expr) : CommandElabM Unit :=
  liftCoreM <| addAndCompile <| .defnDecl { name := `Made ++ Name.mkSimple n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }
def number (v : String) (d : Nat) : CommandElabM Nat := return ((← (IO.getEnv v : IO _)).bind String.toNat?).getD d

run_cmd do
  let A := Made.all a es (← number "STEP" 25) (← number "TSTEP" 200) (← number "WSTEP" 100)
  addC "r1" (toTypeExpr (List UInt64)) (toExpr A.r1)
  addC "wd" (mkConst ``UInt64) (toExpr A.wd)
  let put {α : Type} [ToExpr α] (p : String) (t : Name) (l : List α) : CommandElabM Unit := do
    let mut i := 0
    for s in l do
      addC s!"{p}{i}" (mkConst t) (toExpr s)
      i := i + 1
  put "s" ``GS A.gs
  put "t" ``TS A.ts
  put "u" ``TS A.us
  let mut i := 0
  for v in A.ws_ do
    addC s!"v{i}" (← liftCoreM (pure (toTypeExpr (List UInt64 × List UInt64)))) (toExpr v)
    i := i + 1
  let some f ← (IO.getEnv "COUNTS" : IO _) | throwError "COUNTS is not set"
  IO.FS.writeFile f s!"{A.gs.length - 1} {A.ts.length - 1} {A.us.length - 1} {A.ws_.length - 1}\n"
end Made
