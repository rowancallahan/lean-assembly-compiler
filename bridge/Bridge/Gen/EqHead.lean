/- Bridge.Gen.EqHead: the head `Eq` from ACCEPTANCE. con-leche pins `Eq` as a basis block (`eqK`), so `blockHas`
never sees it; as for `Nat` (`NatLit`), a record recognised as the Eq pin installs con-leche's annotated `eqA`
(`DeclBasisRun`), and `eqA`'s stored type is the head's telescope (kernel decide). -/
import Bridge.Real.NatLit
import Bridge.GenIte

namespace Bridge.Gen
open ConLeche ConLeche.Cached ConLeche.Semantics Bridge.Real Bridge.Real.Engine Bridge.Real.NatLit
open Bridge.Real.NanoDen (nm)

universe w
variable {pins : List NatOpPinSet}

/-- the stream holds a record con-leche recognises as its pinned `Eq` block -/
def eqPin (ds : Array Declaration) : Bool := ds.any fun | .indDecl b _ => basisPinHit b == some .eqK | _ => false

theorem eqPin_of {ds : Array Declaration} (h : eqPin ds = true) :
    ∃ b nP, Declaration.indDecl b nP ∈ ds ∧ basisPinHit b = some .eqK := by
  obtain ⟨d, hd, hp⟩ := Array.any_eq_true'.mp h
  match d, hp with
  | .indDecl b nP, hp => exact ⟨b, nP, hd, by simpa using hp⟩

theorem eqPin_step {block : List ConstantInfo} {nP : Nat} (hpin : basisPinHit block = some .eqK)
    (c : ConstantInfo) (hc : c ∈ BasisKind.eqK.declsA) :
    ∀ (env env₂ : Env) (F : Nat), checkDecl .verified (fueledOps .verified F) pins env (.indDecl block nP) = .ok env₂ →
      c ∈ env₂.consts := by
  intro env env₂ F h
  have hrun := Semantics.checkDeclRun_ofEnvFactsK h
  simp only [Semantics.DeclRun, hpin] at hrun
  exact basisInstall_mem hrun.2 c hc

/-- the binder data of a Π telescope, `k` binders deep -/
def metasOf : Nat → Expr → List BinderMeta
  | k + 1, .forallE _ b m => m :: metasOf k b
  | _, _ => []

def eqHead : Head := ⟨[nm "u"], [.sort (.param (nm "u")), .bvar 0, .bvar 1], .sort .zero⟩

theorem eqA_shape : eqA.toConstantVal.name = nm "Eq" ∧ eqA.toConstantVal.levelParams = eqHead.ps ∧
    (metasOf 3 eqA.toConstantVal.type).length = eqHead.Ts.length ∧
    eqA.toConstantVal.type = piN (eqHead.Ts.zip (metasOf 3 eqA.toConstantVal.type)) eqHead.B := by
  decide +kernel

/-- **`Eq` is stored as the head `eqHead`**, from acceptance and the Eq pin record -/
theorem eq_stored (V : Type w) [SetTheory V] {ds : Array Declaration} {env : Env}
    (accepted : checkDecls .verified pins ds = .ok env) (hpin : eqPin ds = true) :
    NanoDen.IndStored env [(nm "Eq", eqHead)] := by
  obtain ⟨b, nP, hb, hp⟩ := eqPin_of hpin
  have h := checkDecls_step_mem V accepted hb eqA (eqPin_step hp eqA (by show eqA ∈ [eqA, eqReflA, eqRecA]; simp))
  obtain ⟨e1, e2, e3, e4⟩ := eqA_shape
  have hf : env.find? (nm "Eq") = some eqA := by
    have := find?_of_mem_nodup h.2 h.1; exact e1 ▸ this
  intro p hp'
  simp only [List.mem_singleton] at hp'; subst hp'
  exact ⟨eqA, hf, e2, _, e3, e4⟩

end Bridge.Gen
