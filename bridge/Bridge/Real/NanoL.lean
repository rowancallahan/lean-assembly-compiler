/- Bridge.Real.NanoL: growth step `ite`, nano side.

Source `srcL` = "def m (x : List UInt8) : List UInt8 :=\n  put [] (if rd x 0 < 5 then 1 else 2)\n"; emitted `oL`
(a literal, not re-checked here: its `#eval` file CheckNano.lean is removed, Testing/notes/ARCHIVE.md).  `ev_mainL`: on input `inp`, `Ev` gives `[outL inp]`,
`outL inp = (if (inp.getD 0 0).toUInt64 < 5 then 1 else 2).toUInt8`. -/
import Bridge.Real.NanoR

namespace Bridge.Real.NanoL
open ExprSpec Bridge.Real.NanoTiny Bridge.Real.NanoR

def U : X := .c "UInt64" []
def condX : X := apps (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], rdX, litUX 5]
def decX : X := apps (.c "UInt64.decLt" []) [rdX, litUX 5]
def iteX' : X := apps (.c "ite" [1]) [U, condX, decX, litUX 1, litUX 2]
def bodyL : X := apps (.c "put" []) [nilX, iteX']
def oL : List (String × X × X) := [("m", .pi LU8 LU8, .lam LU8 bodyL)]

def outL (inp : List UInt8) : UInt8 := (if (inp.getD 0 0).toUInt64 < 5 then (1 : UInt64) else 2).toUInt8

/-- `rd x 0` on the input (any program not defining `rd`) -/
theorem ev_rdG {P : Prog} (hP : P.lookup "rd" = none) {inp : List UInt8} {r : V}
    (h : Ev P [.l inp] rdX r) : r = .w (inp.getD 0 0).toUInt64 := by
  generalize he : rdX = e at h
  have hk : rdX = apps (.c "rd" []) [.bv 0, litUX 0] := rfl
  cases h with
  | prim ha hp =>
    rw [hk] at he; obtain ⟨rfl, -, rfl⟩ := apps_c_inj he
    cases ha with
    | cons h1 h2 =>
      cases h2 with
      | cons h3 h4 =>
        cases h4
        rw [ev_bv0 h1, ev_litU 0 h3] at hp
        simp [prim] at hp; rw [← hp]; rfl
  | call ha hl => rw [hk] at he; obtain ⟨rfl, -, rfl⟩ := apps_c_inj he; rw [hP] at hl; cases hl
  | nil => cases he
  | bv => cases he
  | lt => cases he
  | litU => rw [hk] at he; exact absurd (apps_c_inj he).1 (by simp)
  | litN => rw [hk] at he; exact absurd (apps_c_inj he).1 (by simp)
  | bin => rw [hk] at he; exact absurd (apps_c_inj he).2.2 (by simp)
  | binN => rw [hk] at he; exact absurd (apps_c_inj he).2.2 (by simp)
  | iteT => rw [hk] at he; exact absurd (apps_c_inj he).1 (by simp)
  | iteF => rw [hk] at he; exact absurd (apps_c_inj he).1 (by simp)
  | mk => rw [hk] at he; exact absurd (apps_c_inj he).1 (by simp)
  | cases => rw [hk] at he; exact absurd (apps_c_inj he).1 (by simp)
  | natZ => rw [hk] at he; exact absurd (apps_c_inj he).1 (by simp)
  | natS => rw [hk] at he; exact absurd (apps_c_inj he).1 (by simp)


end Bridge.Real.NanoL
