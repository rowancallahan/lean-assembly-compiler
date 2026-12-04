/- Bridge.Real.NanoNDen: growth step `len`, con-leche side: `len` of the encoded input by induction on the
input list in the model (`NanoLDen.conv_len`, from the stored `len_nil`, `len_cons`). -/
import Bridge.Real.NanoCDen
import Bridge.Real.NanoN

namespace Bridge.Real.NanoNDen
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.ModelExists2 Bridge.Real.Engine
open Bridge.Real.NanoDen
open Bridge.Real.NanoRDen (litUC rdC u8ofC)
open Bridge.Real.NanoLDen
open Bridge.Real.NanoADen (conv_out cong_cons1 cong_u8of)
open Bridge.Real.Tiny (natC succC natV)

universe w
variable {V : Type w} [SetTheory V]

def bodyNC (x : Expr) : Expr := putC nilC (lenC x)
def mEqN : Thm := ⟨nm "m_eq", [LU8c], L1, LU8c, .app (.const (nm "m") []) (.bvar 0), bodyNC (.bvar 0)⟩
def thmsN : List Thm := mEqN :: thmsP

def recsOkN (ds : Array Declaration) : Bool :=
  ((defHeads ++ defHeadsL).all fun p => ds.any fun | .defnDecl cv _ _ => cv == ⟨p.1, p.2.ps, piV p.2.Ts p.2.B⟩ | _ => false) &&
  ((NanoRDen.opEqT :: thmsN).all fun t => ds.any fun | .thmDecl cv _ => cv == ⟨t.n, [], t.stmt⟩ | _ => false)

/-- **the run of `m` on any input, in the model** -/
theorem run (inp : List UInt8) :
    Conv NanoLDen.tab NanoLDen.eqs thmsN [] (.app (.const (nm "m") []) (encL inp)) (encL [NanoN.outN inp]) LU8c := by
  have hx := hty_encL inp
  have c0 : Conv NanoLDen.tab NanoLDen.eqs thmsN [] (.app (.const (nm "m") []) (encL inp)) (bodyNC (encL inp)) LU8c :=
    .inst (t := mEqN) (as := [encL inp]) (by simp [thmsN]) (.cons hx .nil)
  have cP : C (bodyNC (encL inp)) (putC nilC (u64ofC (litC inp.length))) LU8c :=
    cong_put hty_nil (hty_len hx) (conv_len inp)
  have e : encL [NanoN.outN inp] = consC (u8ofC (litC (inp.length % 256))) nilC := by
    simp only [encL, byteC, u8ofC, litC, NanoN.outN_toNat]
  rw [e]
  exact .trans c0 (Conv.mono (fun t ht => List.mem_cons_of_mem _ ht) (.trans cP (conv_out _)))

/-! ## the semantic side (structure as `NanoLDen`) -/

section
variable {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
  (acc : Stores ds env) (hnat : natLitSupported env = true)
  (hind : IndStored env (IndHeads.blockHeads blocksL)) (hrec : recsOkN ds = true) (M : Model V env)
include acc hnat hind hrec


end

end Bridge.Real.NanoNDen
