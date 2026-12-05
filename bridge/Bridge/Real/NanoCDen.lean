/- Bridge.Real.NanoCDen: growth step `calls`, con-leche side.
`m`'s stored equation mentions `f`; `f`'s stored equation (`f_eq`, in the shared prelude) is its emitted body; the
call is a congruence step followed by `f_eq`'s instance at the argument, then the arithmetic library. -/
import Bridge.Real.NanoADen
import Bridge.Real.NanoC

namespace Bridge.Real.NanoCDen
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.ModelExists2 Bridge.Real.Engine
open Bridge.Real.NanoDen
open Bridge.Real.NanoRDen (litUC rdC u8ofC)
open Bridge.Real.NanoLDen
open Bridge.Real.NanoADen (conv_out cong_cons1 cong_u8of)
open Bridge.Real.Tiny (natC succC natV)

universe w
variable {V : Type w} [SetTheory V]

def callC (x : Expr) : Expr := .app (.const (nm2 "NanoTest" "f") []) (rdC x)
def bodyCC (x : Expr) : Expr := putC nilC (mul64C (callC x) (litUC 2))
def mEqC : Thm := ⟨nm "m_eq", [LU8c], L1, LU8c, .app (.const (nm "m") []) (.bvar 0), bodyCC (.bvar 0)⟩
def thmsC : List Thm := mEqC :: thmsP

def recsOkC (ds : Array Declaration) : Bool :=
  ((defHeads ++ defHeadsL).all fun p => ds.any fun | .defnDecl cv _ _ => cv == ⟨p.1, p.2.ps, piV p.2.Ts p.2.B⟩ | _ => false) &&
  ((NanoRDen.opEqT :: thmsC).all fun t => ds.any fun | .thmDecl cv _ => cv == ⟨t.n, [], t.stmt⟩ | _ => false)

theorem hty_f {a : Expr} (ha : HasTy NanoLDen.tab NanoLDen.eqs [] a u64C) :
    HasTy NanoLDen.tab NanoLDen.eqs [] (.app (.const (nm2 "NanoTest" "f") []) a) u64C :=
  HasTy.head (n := nm2 "NanoTest" "f") (us := []) (h := ⟨[], [u64C], u64C⟩) (as := [a]) (by decide +kernel) rfl (.cons ha .nil)

/-- **the run of `m` on any input, in the model** -/
theorem run (inp : List UInt8) :
    Conv NanoLDen.tab NanoLDen.eqs thmsC [] (.app (.const (nm "m") []) (encL inp)) (encL [NanoC.outC inp]) LU8c := by
  have hx := hty_encL inp
  have hR := hty_rd hx
  have c0 : Conv NanoLDen.tab NanoLDen.eqs thmsC [] (.app (.const (nm "m") []) (encL inp)) (bodyCC (encL inp)) LU8c :=
    .inst (t := mEqC) (as := [encL inp]) (by simp [thmsC]) (.cons hx .nil)
  have cR := conv_rd inp
  have c1 : C (litUC 1) (u64ofC (litC 1)) u64C := .inst (t := lit64) (as := [litC 1]) (by simp [thmsP]) (.cons .lit .nil)
  have c2 : C (litUC 2) (u64ofC (litC 2)) u64C := .inst (t := lit64) (as := [litC 2]) (by simp [thmsP]) (.cons .lit .nil)
  -- the call: f's stored equation at the argument
  have cF : C (callC (encL inp)) (add64C (rdC (encL inp)) (litUC 1)) u64C :=
    .inst (t := fEq) (as := [rdC (encL inp)]) (by simp [thmsP]) (.cons hR .nil)
  have cA : C (callC (encL inp)) (u64ofC (litC ((inp.getD 0 0).toNat + 1))) u64C :=
    .trans cF (.trans (cong_add64 hR (hty_litU 1) cR c1)
      (.trans (.inst (t := brAdd64) (as := [litC _, litC 1]) (by simp [thmsP]) (.cons .lit (.cons .lit .nil)))
        (cong_u64of (hty_natAdd .lit .lit) (conv_add _ _))))
  have hCall := hty_f hR
  have cM : C (mul64C (callC (encL inp)) (litUC 2)) (u64ofC (litC (((inp.getD 0 0).toNat + 1) * 2))) u64C :=
    .trans (cong_mul64 hCall (hty_litU 2) cA c2)
      (.trans (.inst (t := brMul64) (as := [litC _, litC 2]) (by simp [thmsP]) (.cons .lit (.cons .lit .nil)))
        (cong_u64of (hty_natMul .lit .lit) (conv_mul _ _)))
  have cP : C (bodyCC (encL inp)) (putC nilC (u64ofC (litC (((inp.getD 0 0).toNat + 1) * 2)))) LU8c :=
    cong_put hty_nil (hty_mul64 hCall (hty_litU 2)) cM
  have e : encL [NanoC.outC inp] = consC (u8ofC (litC (((inp.getD 0 0).toNat + 1) * 2 % 256))) nilC := by
    simp only [encL, byteC, u8ofC, litC, NanoC.outC_toNat]
  rw [e]
  exact .trans c0 (Conv.mono (fun t ht => List.mem_cons_of_mem _ ht) (.trans cP (conv_out _)))

/-! ## the semantic side (structure as `NanoLDen`) -/

section
variable {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
  (acc : Stores ds env) (hnat : natLitSupported env = true)
  (hind : IndStored env (IndHeads.blockHeads blocksL)) (hrec : recsOkC ds = true) (M : Model V env)
include acc hnat hind hrec


end

end Bridge.Real.NanoCDen
