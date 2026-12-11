/- `readMemory` bytewise (the same facts as Nano/Run/HostGen.lean and HostOk.lean, restated here so that `Read`,
`Step` and the `M1*` files import no Nano module; the `X*` files and `JX86*` do import Nano). -/
import Spec.Top
namespace X86K
open Proven.Top

theorem add_ofNat (a : UInt64) (o : Nat) : a + o.toUInt64 = UInt64.ofNat (a.toNat + o) := by
  apply UInt64.toNat_inj.1; simp [UInt64.toNat_add]

theorem mapM_get (g : Nat → Option UInt8) : ∀ (l : List Nat) (bs : List UInt8), l.mapM g = some bs →
    bs.length = l.length ∧ ∀ i (hi : i < l.length), g l[i] = bs[i]?
  | [], bs, h => by simp at h; subst h; simp
  | a :: l, bs, h => by
    rw [List.mapM_cons] at h
    cases ha : g a with
    | none => simp [ha] at h
    | some v =>
      cases hl : l.mapM g with
      | none => simp [ha, hl] at h
      | some r =>
        simp [ha, hl] at h; subst h
        obtain ⟨h1, h2⟩ := mapM_get g l r hl
        refine ⟨by simp [h1], fun i hi => ?_⟩
        cases i with
        | zero => simpa using ha
        | succ i => simpa using h2 i (by simp at hi; omega)

theorem read_some {st : MachineState} {a : UInt64} {n : Nat} {bs : List UInt8} (h : readMemory st a n = some bs) :
    bs.length = n ∧ ∀ i, i < n → st.memory (UInt64.ofNat (a.toNat + i)) = bs[i]? := by
  obtain ⟨h1, h2⟩ := mapM_get _ _ _ h
  refine ⟨by simpa using h1, fun i hi => ?_⟩
  have := h2 i (by simpa using hi)
  simp only [List.getElem_range] at this
  rw [← add_ofNat]; exact this

theorem mapM_of (g : Nat → Option UInt8) : ∀ (l : List Nat) (bs : List UInt8), bs.length = l.length →
    (∀ i (hi : i < l.length), g l[i] = bs[i]?) → l.mapM g = some bs
  | [], [], _, _ => by simp
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: bs, h, hg => by
    rw [List.mapM_cons, show g a = some b from hg 0 (by simp),
      mapM_of g l bs (by simpa using h) (fun i hi => hg (i + 1) (by simp; omega))]
    rfl

theorem read_of {st : MachineState} {a : UInt64} {y : List UInt8}
    (h : ∀ i, i < y.length → st.memory (UInt64.ofNat (a.toNat + i)) = some (y.getD i 0)) :
    readMemory st a y.length = some y := by
  refine mapM_of _ _ _ (by simp) fun i hi => ?_
  simp only [List.getElem_range, add_ofNat]
  rw [h i (by simpa using hi), List.getElem?_eq_getElem (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < y.length by simpa using hi)]

end X86K
