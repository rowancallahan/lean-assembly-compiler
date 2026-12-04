/- Bridge.Real.NanoFDen: growth step `fuel loop`, con-leche side.  The loop `lp` is computed in the model by
induction on the fuel literal (`NanoLDen.conv_lp`, from the stored structural equations `lp_zero`, `lp_succ`). -/
import Bridge.Real.NanoADen
import Bridge.Real.NanoF

namespace Bridge.Real.NanoFDen
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.ModelExists2 Bridge.Real.Engine
open Bridge.Real.NanoDen
open Bridge.Real.NanoRDen (litUC rdC u8ofC)
open Bridge.Real.NanoLDen
open Bridge.Real.NanoADen (conv_out cong_cons1 cong_u8of)
open Bridge.Real.Tiny (natC succC natV)

universe w
variable {V : Type w} [SetTheory V]

def bodyFC (x : Expr) : Expr := putC nilC (lpC (ofNatNatC (litC 3)) x (rdC x))
def mEqF : Thm := ⟨nm "m_eq", [LU8c], L1, LU8c, .app (.const (nm "m") []) (.bvar 0), bodyFC (.bvar 0)⟩
def thmsF : List Thm := mEqF :: thmsP

def recsOkF (ds : Array Declaration) : Bool :=
  ((defHeads ++ defHeadsL).all fun p => ds.any fun | .defnDecl cv _ _ => cv == ⟨p.1, p.2.ps, piV p.2.Ts p.2.B⟩ | _ => false) &&
  ((NanoRDen.opEqT :: thmsF).all fun t => ds.any fun | .thmDecl cv _ => cv == ⟨t.n, [], t.stmt⟩ | _ => false)

/-- **the run of `m` on any input, in the model** -/
theorem run (inp : List UInt8) :
    Conv NanoLDen.tab NanoLDen.eqs thmsF [] (.app (.const (nm "m") []) (encL inp)) (encL [NanoF.outF inp]) LU8c := by
  have hx := hty_encL inp
  have hR := hty_rd hx
  have c0 : Conv NanoLDen.tab NanoLDen.eqs thmsF [] (.app (.const (nm "m") []) (encL inp)) (bodyFC (encL inp)) LU8c :=
    .inst (t := mEqF) (as := [encL inp]) (by simp [thmsF]) (.cons hx .nil)
  have c3 : C (ofNatNatC (litC 3)) (litC 3) natC :=
    .inst (t := NanoDen.brLitN) (as := [litC 3]) (by simp [thmsP]) (.cons .lit .nil)
  have cL : C (lpC (ofNatNatC (litC 3)) (encL inp) (rdC (encL inp)))
      (u64ofC (litC ((inp.getD 0 0).toNat + 3))) u64C :=
    .trans (cong_lp (hty_ofNatNat .lit) hx hR c3 (conv_rd inp)) (conv_lp hx 3 _)
  have cP : C (bodyFC (encL inp)) (putC nilC (u64ofC (litC ((inp.getD 0 0).toNat + 3)))) LU8c :=
    cong_put hty_nil (hty_lp (hty_ofNatNat .lit) hx hR) cL
  have e : encL [NanoF.outF inp] = consC (u8ofC (litC (((inp.getD 0 0).toNat + 3) % 256))) nilC := by
    simp only [encL, byteC, u8ofC, litC, NanoF.outF_toNat]
  rw [e]
  exact .trans c0 (Conv.mono (fun t ht => List.mem_cons_of_mem _ ht) (.trans cP (conv_out _)))

/-! ## the semantic side (structure as `NanoLDen`) -/

section
variable {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
  (acc : Stores ds env) (hnat : natLitSupported env = true)
  (hind : IndStored env (IndHeads.blockHeads blocksL)) (hrec : recsOkF ds = true) (M : Model V env)
include acc hnat hind hrec


end

end Bridge.Real.NanoFDen
