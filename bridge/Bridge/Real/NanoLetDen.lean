/- Bridge.Real.NanoLetDen: growth step `let`, con-leche side.  con-leche stores a `let` zeta-inlined (`AnnotOf`), so the
stored `m_eq` is `m x = put [] (rd x 0 * 3 + rd x 0)`: no binder.  Same prelude as `u64 ops`. -/
import Bridge.Real.NanoADen
import Bridge.Real.NanoLet

namespace Bridge.Real.NanoLetDen
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.ModelExists2 Bridge.Real.Engine
open Bridge.Real.NanoDen
open Bridge.Real.NanoRDen (litUC rdC u8ofC)
open Bridge.Real.NanoLDen
open Bridge.Real.NanoADen (conv_out cong_cons1 cong_u8of)
open Bridge.Real.Tiny (natC succC natV)

universe w
variable {V : Type w} [SetTheory V]

def bodyTC (x : Expr) : Expr := putC nilC (add64C (mul64C (rdC x) (litUC 3)) (rdC x))
def mEqT : Thm := ⟨nm "m_eq", [LU8c], L1, LU8c, .app (.const (nm "m") []) (.bvar 0), bodyTC (.bvar 0)⟩
def thmsT : List Thm := mEqT :: thmsP

def recsOkT (ds : Array Declaration) : Bool :=
  ((defHeads ++ defHeadsL).all fun p => ds.any fun | .defnDecl cv _ _ => cv == ⟨p.1, p.2.ps, piV p.2.Ts p.2.B⟩ | _ => false) &&
  ((NanoRDen.opEqT :: thmsT).all fun t => ds.any fun | .thmDecl cv _ => cv == ⟨t.n, [], t.stmt⟩ | _ => false)

/-- **the run of `m` on any input, in the model** -/
theorem run (inp : List UInt8) :
    Conv NanoLDen.tab NanoLDen.eqs thmsT [] (.app (.const (nm "m") []) (encL inp)) (encL [NanoLet.outT inp]) LU8c := by
  have hx := hty_encL inp
  have hR := hty_rd hx
  have c0 : Conv NanoLDen.tab NanoLDen.eqs thmsT [] (.app (.const (nm "m") []) (encL inp)) (bodyTC (encL inp)) LU8c :=
    .inst (t := mEqT) (as := [encL inp]) (by simp [thmsT]) (.cons hx .nil)
  have cR := conv_rd inp
  have c3 : C (litUC 3) (u64ofC (litC 3)) u64C := .inst (t := lit64) (as := [litC 3]) (by simp [thmsP]) (.cons .lit .nil)
  have hM := hty_mul64 hR (hty_litU 3)
  have cM : C (mul64C (rdC (encL inp)) (litUC 3)) (u64ofC (litC ((inp.getD 0 0).toNat * 3))) u64C :=
    .trans (cong_mul64 hR (hty_litU 3) cR c3)
      (.trans (.inst (t := brMul64) (as := [litC _, litC 3]) (by simp [thmsP]) (.cons .lit (.cons .lit .nil)))
        (cong_u64of (hty_natMul .lit .lit) (conv_mul _ _)))
  have cA : C (add64C (mul64C (rdC (encL inp)) (litUC 3)) (rdC (encL inp)))
      (u64ofC (litC ((inp.getD 0 0).toNat * 3 + (inp.getD 0 0).toNat))) u64C :=
    .trans (cong_add64 hM hR cM cR)
      (.trans (.inst (t := brAdd64) (as := [litC _, litC _]) (by simp [thmsP]) (.cons .lit (.cons .lit .nil)))
        (cong_u64of (hty_natAdd .lit .lit) (conv_add _ _)))
  have cP : C (bodyTC (encL inp)) (putC nilC (u64ofC (litC ((inp.getD 0 0).toNat * 3 + (inp.getD 0 0).toNat)))) LU8c :=
    cong_put hty_nil (hty_add64 hM hR) cA
  have e : encL [NanoLet.outT inp] =
      consC (u8ofC (litC (((inp.getD 0 0).toNat * 3 + (inp.getD 0 0).toNat) % 256))) nilC := by
    simp only [encL, byteC, u8ofC, litC, NanoLet.outT_toNat]
  rw [e]
  exact .trans c0 (Conv.mono (fun t ht => List.mem_cons_of_mem _ ht) (.trans cP (conv_out _)))

/-! ## the semantic side (structure as `NanoLDen`) -/

section
variable {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
  (acc : Stores ds env) (hnat : natLitSupported env = true)
  (hind : IndStored env (IndHeads.blockHeads blocksL)) (hrec : recsOkT ds = true) (M : Model V env)
include acc hnat hind hrec


end

end Bridge.Real.NanoLetDen
