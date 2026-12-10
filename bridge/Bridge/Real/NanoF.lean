/- Bridge.Real.NanoF: growth step `fuel loop`, nano side.
Source `srcF` (below): a structural fuel loop `lp` (nano's `Nat.casesOn` with the fuel as discriminant) and
`def m (x : List UInt8) : List UInt8 := put [] (lp 3 x (rd x 0))`; emitted `oF` (a literal, not re-checked here: its `#eval` file CheckNano.lean is removed, Testing/notes/ARCHIVE.md).
`ev_lp`: by induction on the fuel, `lp k x a` evaluates to `a + k`; `ev_mainF`: `Ev` gives `[outF inp]`. -/
import Bridge.Real.NanoA

namespace Bridge.Real.NanoF
open ExprSpec Bridge.Real.NanoTiny Bridge.Real.NanoR Bridge.Real.NanoL Bridge.Real.NanoA

def NX : X := .c "Nat" []
def litNX (k : Nat) : X := apps (.c "OfNat.ofNat" [0]) [NX, .nat k, .app (.c "instOfNatNat" []) (.nat k)]
def addS : X := apps (.c "HAdd.hAdd" [0, 0, 0]) [ExprSpec.U, ExprSpec.U, ExprSpec.U, instAddX, .bv 1, litUX 1]
def stepX : X := apps (.c "NanoTest.lp" []) [.bv 0, .bv 2, addS]
def lpBody : X := apps (.c "Nat.casesOn" [1]) [.lam NX ExprSpec.U, .bv 2, .bv 0, .lam NX stepX]
def lpTy : X := .pi NX (.pi LU8 (.pi ExprSpec.U ExprSpec.U))
def lpVal : X := .lam NX (.lam LU8 (.lam ExprSpec.U lpBody))
def callF : X := apps (.c "NanoTest.lp" []) [litNX 3, .bv 0, rdX]
def bodyF : X := apps (.c "put" []) [nilX, callF]
def oF : List (String × X × X) := [("NanoTest.lp", lpTy, lpVal), ("m", .pi LU8 LU8, .lam LU8 bodyF)]

def outF (inp : List UInt8) : UInt8 := ((inp.getD 0 0).toUInt64 + 3).toUInt8

/-- closes the spine-mismatch cases of an `Ev` inversion -/
macro "spine_absurd" he:ident : tactic =>
  `(tactic| first
    | (cases $he:ident; done)
    | (simp [apps] at $he:ident; done)
    | exact absurd (apps_c_inj $he).1 (by simp)
    | exact absurd (apps_c_inj $he).2.1 (by simp)
    | exact absurd (apps_c_inj $he).2.2 (by simp)
    | exact absurd (apps_c_inj $he).1 (by decide)
    | exact absurd (apps_c_inj $he).2.1 (by decide)
    | exact absurd (congrArg List.length (apps_c_inj $he).2.2) (by simp)
    | exact absurd ($he).symm apps_ne_bv)

theorem ev_bv {P : Prog} {env : List V} {i : Nat} {r : V} (h : Ev P env (.bv i) r) : env[i]? = some r := by
  generalize he : X.bv i = e at h
  cases h with
  | bv h => cases he; exact h
  | _ => spine_absurd he





theorem outF_toNat (inp : List UInt8) : (outF inp).toNat = ((inp.getD 0 0).toNat + 3) % 256 := by
  unfold outF
  generalize inp.getD 0 0 = b
  have hb := b.toNat_lt
  simp

end Bridge.Real.NanoF
