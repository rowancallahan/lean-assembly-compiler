-- SPDX-License-Identifier: GPL-2.0-only
import Pieces
import Lean
/-! The pieces joined: `Made.t_e70`, `Made.t_e72` and `Made.t_e124`. `Pieces.lean` (made by tree.sh) imports all of them and the other checks (`x_..`, each in a file of its own); `$COUNTS` says how many pieces there are. Here is no kernel run of any size. -/
set_option autoImplicit false
namespace Made
open C Lean Elab Command

run_cmd do
  let some f ← (IO.getEnv "COUNTS" : IO _) | throwError "COUNTS is not set"
  let [n1, n2, n3, n4] := ((← IO.FS.readFile f).trimAscii.toString.splitOn " ").map String.toNat! | throwError "COUNTS"
  let step := ((← (IO.getEnv "STEP" : IO _)).bind String.toNat?).getD 25
  let tstep := ((← (IO.getEnv "TSTEP" : IO _)).bind String.toNat?).getD 200
  let id' (p : String) (i : Nat) := mkIdent (Name.mkSimple s!"{p}{i}")
  -- for one loop: `iter (j * k) first = state j`, one after the other, and `all` for the last
  let chain (pre piece state all : String) (n k : Nat) (iter : TSyntax `term) (add : Ident) : CommandElabM Unit := do
    elabCommand (← `(theorem $(id' pre 0) : $iter (0 * $(quote k)) $(id' state 0) = $(id' state 0) := by rw [Nat.zero_mul]; rfl))
    for i in [0:n] do
      elabCommand (← `(theorem $(id' pre (i + 1)) : $iter ($(quote (i + 1)) * $(quote k)) $(id' state 0) = $(id' state (i + 1)) := by
        rw [Nat.succ_mul, $add:ident, $(id' pre i):ident]; exact $(id' piece i)))
    elabCommand (← `(theorem $(mkIdent (Name.mkSimple all)) : $iter ($(quote n) * $(quote k)) $(id' state 0) = $(id' state n) := $(id' pre n)))
  chain "jg" "g" "s" "all1" n1 step (← `(gIter a)) (mkIdent ``gIter_add)
  chain "jp" "p" "t" "all2" n2 tstep (← `(iter122 (CS.ofList es) (CS.ssize (CS.ofList es)))) (mkIdent ``iter122_add)
  chain "jq" "q" "u" "all3" n3 tstep (← `(iter123 (CS.ofList es) (CS.ssize (CS.ofList es)) ($(id' "t" n2)).z)) (mkIdent ``iter123_add)
  let wstep := ((← (IO.getEnv "WSTEP" : IO _)).bind String.toNat?).getD 100
  chain "jw" "w" "v" "all4" n4 wstep (← `(wIter a)) (mkIdent ``wIter_add)
  elabCommand (← `(theorem $(mkIdent `x_width) : C.g53 a = (a, wd) := by
    have q := $(mkIdent `all4)
    rw [x_v0] at q
    exact width_of a ($(quote n4) * $(quote wstep)) $(id' "v" n4) wd (by decide) q x_wdone x_wd))
  elabCommand (← `(theorem $(mkIdent `run) (fuel : Nat) (h : fuel = 16777216) : C.g39 fuel a ($(id' "s" 0)).r ($(id' "s" 0)).o ($(id' "s" 0)).k ($(id' "s" 0)).t ($(id' "s" 0)).f = ($(mkIdent `Made.r1), es) :=
    g39_ends a fuel ($(quote n1) * $(quote step)) $(id' "s" 0) $(id' "s" n1) ($(mkIdent `Made.r1), es) (by rw [h]; decide) $(mkIdent `all1) x_done x_end))
  elabCommand (← `(theorem $(mkIdent `tr) (fuel : Nat) (h : fuel = 16777216) : e124At fuel (CS.ofList es) = ($(id' "u" n3)).o := by
    have q2 := $(mkIdent `all2); have q3 := $(mkIdent `all3)
    rw [x_t0] at q2; rw [x_u0] at q3
    exact e124_of fuel ($(quote n2) * $(quote tstep)) ($(quote n3) * $(quote tstep)) (CS.ofList es) $(id' "t" n2) $(id' "u" n3) (by rw [h]; decide) (by rw [h]; decide)
      x_some x_few q2 x_tdone x_fits x_z0 q3 x_udone))
  elabCommand (← `(theorem $(mkIdent `t_e124) : CS.abs (CS.e124 (CS.ofList es)) = ws := by
    rw [e124_at, $(mkIdent `tr):ident _ rfl]; exact x_abs))
  elabCommand (← `(theorem $(mkIdent `t_e70_at) (fuel : Nat) (h : fuel = 16777216) : e70At fuel a C.g_999 = es := by
    refine e70_of fuel a C.g_999 wd r1 es x_short x_irv $(mkIdent `x_width) x_w0 ?_ x_good x_s1 x_s2
    have q := $(mkIdent `run) fuel h
    rw [x_start] at q
    exact q))
  elabCommand (← `(theorem $(mkIdent `t_e70) : C.e70 a C.g_999 = es := (e70_at a C.g_999).trans ($(mkIdent `t_e70_at):ident _ rfl)))
  logInfo m!"joined: {n1} + {n2} + {n3} + {n4} pieces"

theorem t_e72 : (C.e72 16777216 es 0 == 0) = false := by
  have small : ∀ v ∈ es, ¬ 4294967295 < v := fun v hv => of_decide_eq_true (List.all_eq_true.1 x_small v hv)
  have q := e72_of es (by have := x_len; omega) small 16777216 0 (by have := x_len; omega) (Nat.zero_le _)
  rw [show (0 : Nat).toUInt64 = 0 from rfl] at q; rw [q]; rfl
end Made
