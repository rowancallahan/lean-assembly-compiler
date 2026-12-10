/- Bridge.Real.NanoSDen: growth step `u64 ops` (`-` on UInt64), con-leche side.
Same prelude as the `ite` step (`NanoLDen.thmsP`, heads `NanoLDen.tab`); only `m_eq` differs.  The arithmetic is
done in the model: `br_mul64`/`br_add64` to `UInt64.ofNat` of Nat `*`/`+`, those by `conv_mul`/`conv_add`
(induction on literals), the byte by `put_nil`, `u8_mod` and `conv_modG`. -/
import Bridge.Real.NanoLDen
import Bridge.Real.NanoS
import Bridge.Real.NanoADen

namespace Bridge.Real.NanoSDen
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.ModelExists2 Bridge.Real.Engine
open Bridge.Real.NanoDen
open Bridge.Real.NanoRDen (litUC rdC u8ofC)
open Bridge.Real.NanoLDen
open Bridge.Real.NanoADen (conv_out cong_cons1 cong_u8of)
open Bridge.Real.Tiny (natC succC natV)

universe w
variable {V : Type w} [SetTheory V]

def bodySC (x : Expr) : Expr := putC nilC (sub64C (rdC x) (litUC 3))
def mEqS : Thm := ⟨nm "m_eq", [LU8c], L1, LU8c, .app (.const (nm "m") []) (.bvar 0), bodySC (.bvar 0)⟩
def thmsS : List Thm := mEqS :: thmsP

def recsOkS (ds : Array Declaration) : Bool :=
  ((defHeads ++ defHeadsL).all fun p => ds.any fun | .defnDecl cv _ _ => cv == ⟨p.1, p.2.ps, piV p.2.Ts p.2.B⟩ | _ => false) &&
  ((NanoRDen.opEqT :: thmsS).all fun t => ds.any fun | .thmDecl cv _ => cv == ⟨t.n, [], t.stmt⟩ | _ => false)

/-- `a + (2^64 - 3 % 2^64)` on literals -/
theorem conv_subLit (a : Nat) :
    C (natAddC (litC a) (natSubC (ofNatNatC (litC big)) (natModC (litC 3) (ofNatNatC (litC big)))))
      (litC (a + (big - 3))) natC := by
  have cb : C (ofNatNatC (litC big)) (litC big) natC :=
    .inst (t := NanoDen.brLitN) (as := [litC big]) (by simp [thmsP]) (.cons .lit .nil)
  have cm : C (natModC (litC 3) (ofNatNatC (litC big))) (litC 3) natC := conv_mod 3 big (by decide)
  have hsub : HasTy NanoLDen.tab NanoLDen.eqs [] (natSubC (ofNatNatC (litC big)) (natModC (litC 3) (ofNatNatC (litC big)))) natC :=
    hty_natSub (hty_ofNatNat .lit) (hty_natMod .lit (hty_ofNatNat .lit))
  have cs : C (natSubC (ofNatNatC (litC big)) (natModC (litC 3) (ofNatNatC (litC big)))) (litC (big - 3)) natC :=
    .trans (cong_natSub (hty_ofNatNat .lit) (hty_natMod .lit (hty_ofNatNat .lit)) cb cm) (conv_nsub 3 big)
  exact .trans (cong_natAdd .lit hsub (refl' .lit) cs) (conv_add a (big - 3))

/-- **the run of `m` on any input, in the model** -/
theorem run (inp : List UInt8) :
    Conv NanoLDen.tab NanoLDen.eqs thmsS [] (.app (.const (nm "m") []) (encL inp)) (encL [NanoS.outS inp]) LU8c := by
  have hx := hty_encL inp
  have hR := hty_rd hx
  have c0 : Conv NanoLDen.tab NanoLDen.eqs thmsS [] (.app (.const (nm "m") []) (encL inp)) (bodySC (encL inp)) LU8c :=
    .inst (t := mEqS) (as := [encL inp]) (by simp [thmsS]) (.cons hx .nil)
  have cR := conv_rd inp
  have c3 : C (litUC 3) (u64ofC (litC 3)) u64C := .inst (t := lit64) (as := [litC 3]) (by simp [thmsP]) (.cons .lit .nil)
  have hS := hty_sub64 hR (hty_litU 3)
  have cS : C (sub64C (rdC (encL inp)) (litUC 3)) (u64ofC (litC ((inp.getD 0 0).toNat + (big - 3)))) u64C :=
    .trans (cong_sub64 hR (hty_litU 3) cR c3)
      (.trans (.inst (t := brSub64) (as := [litC _, litC 3]) (by simp [thmsP]) (.cons .lit (.cons .lit .nil)))
        (cong_u64of (hty_natAdd .lit (hty_natSub (hty_ofNatNat .lit) (hty_natMod .lit (hty_ofNatNat .lit))))
          (conv_subLit _)))
  have cP : C (bodySC (encL inp)) (putC nilC (u64ofC (litC ((inp.getD 0 0).toNat + (big - 3))))) LU8c :=
    cong_put hty_nil hS cS
  have e : encL [NanoS.outS inp] = consC (u8ofC (litC (((inp.getD 0 0).toNat + (big - 3)) % 256))) nilC := by
    simp only [encL, byteC, u8ofC, litC, NanoS.outS_toNat, big]
  rw [e]
  exact .trans c0 (Conv.mono (fun t ht => List.mem_cons_of_mem _ ht) (.trans cP (conv_out _)))

/-! ## the semantic side (structure as `NanoLDen`) -/

section
variable {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
  (acc : Stores ds env) (hnat : natLitSupported env = true)
  (hind : IndStored env (IndHeads.blockHeads blocksL)) (hrec : recsOkS ds = true) (M : Model V env)
include acc hnat hind hrec


end

end Bridge.Real.NanoSDen
