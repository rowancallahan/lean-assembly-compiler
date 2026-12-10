/- Bridge.Real.NanoS: growth step `-` (UInt64 subtraction), nano side.
Source `srcS` = "def m (x : List UInt8) : List UInt8 :=\n  put [] (rd x 0 - 3)\n"; emitted `oS` (a literal, not re-checked here: its `#eval` file CheckNano.lean is removed, Testing/notes/ARCHIVE.md).
`ev_mainS`: on input `inp`, `Ev` gives `[outS inp]`, `outS inp = ((inp.getD 0 0).toUInt64 - 3).toUInt8`. -/
import Bridge.Real.NanoA

namespace Bridge.Real.NanoS
open ExprSpec Bridge.Real.NanoTiny Bridge.Real.NanoR Bridge.Real.NanoL
open Bridge.Real.NanoA (ev_bin6)

def instSubX : X := apps (.c "instHSub" [0]) [ExprSpec.U, .c "instSubUInt64" []]
def subX : X := apps (.c "HSub.hSub" [0, 0, 0]) [ExprSpec.U, ExprSpec.U, ExprSpec.U, instSubX, rdX, litUX 3]
def bodyS : X := apps (.c "put" []) [nilX, subX]
def oS : List (String × X × X) := [("m", .pi LU8 LU8, .lam LU8 bodyS)]

def outS (inp : List UInt8) : UInt8 := ((inp.getD 0 0).toUInt64 - 3).toUInt8

theorem lookup_rd : (progOf oS).lookup "rd" = none := by
  have : ("rd" == "m") = false := by decide
  simp [progOf, oS, List.lookup, this]

theorem ev_sub {inp : List UInt8} {r : V} (h : Ev (progOf oS) [.l inp] subX r) :
    r = .w ((inp.getD 0 0).toUInt64 - 3) := by
  obtain ⟨x, y, z, hb, ha, hc, rfl⟩ := ev_bin6 (by simp) h
  have e1 := ev_rdG lookup_rd ha; have e2 := ev_litU 3 hc
  simp only [V.w.injEq] at e1 e2; subst e1 e2
  simp [binV] at hb; rw [← hb]; simp


theorem outS_toNat (inp : List UInt8) :
    (outS inp).toNat = ((inp.getD 0 0).toNat + (18446744073709551616 - 3)) % 256 := by
  unfold outS
  generalize inp.getD 0 0 = b
  have hb := b.toNat_lt
  have hc : b.toUInt64.toNat = b.toNat := by simp
  have h3 : (3 : UInt64).toNat = 3 := rfl
  rw [UInt64.toNat_toUInt8, UInt64.toNat_sub, hc, h3]
  omega

end Bridge.Real.NanoS
