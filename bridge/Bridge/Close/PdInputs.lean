/- Bridge.Close.PdInputs (ENTRY-SRC): inputs of ALT-A's `pdB_full` (Close/FullPdIt).
* `pd_hty`: the N-form's `tyOk` at the program table, for every `.pd` record of `genClose kf o`: it is the third
  `tyOk` conjunct of `Thm.ok` of the def's own equation `n.eq`, which is in `fragThms kf o`. -/
import Bridge.Close.RecNodup
import Bridge.Gen.ProgCkFacts

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- a def's own equation (non-loop body) -/
def eqThmOf (ps : List Sh) (res : Sh) (b : X) (n : Name) : Thm :=
  ⟨n.str "eq", ps.map trS, AddOne.L1, trS res, apps (.const n []) (bvarsE ps.length), N n 0 ps.reverse b⟩



/-- a plain (non-loop) def's own equation is in `defEqs` -/
theorem defEqs_plain {sig : String → Option (List Sh × Sh)} {kf : Nat} {n : String} {ty val : X}
    {ps : List Sh} {res : Sh} {b : X} (hs : sigTy ty = some (ps, res)) (hb : strip ps.length val = some b)
    (hl : ∀ ls Mo fi z T s, b ≠ .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s)) :
    eqThmOf ps res b (trName n) ∈ defEqs sig kf (n, ty, val) := by
  unfold defEqs
  simp only [hs, hb]
  first
  | exact List.mem_cons_self ..
  | (split
     · rename_i ls Mo fi z T s heq; exact absurd heq (hl ls Mo fi z T s)
     · exact List.mem_cons_self ..)

/-- **`kindB_pd`'s `hty`, per def** (the form of `hdef`) -/
theorem def_hty {kf K : Nat} {o : List (String × X × X)} {tab : Tab} {n : String} {ty val : X}
    {ps : List Sh} {res : Sh} {b : X} (he : (n, ty, val) ∈ o) (hs : sigTy ty = some (ps, res))
    (hb : strip ps.length val = some b)
    (hl : ∀ ls Mo fi z T s, b ≠ .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s))
    (hthm : (Gen.fragThms kf o).all (fun t => t.ok tab Gen.fragEqs K) = true) :
    tyOk tab Gen.fragEqs (ps.reverse.map trS) K (N (trName n) 0 ps.reverse b) (trS res) = true := by
  have ht : eqThmOf ps res b (trName n) ∈ Gen.fragThms kf o :=
    List.mem_append_right _ (List.mem_flatMap.2 ⟨_, he, defEqs_plain hs hb hl⟩)
  have hok := List.all_eq_true.1 hthm _ ht
  simp only [Thm.ok, Bool.and_eq_true] at hok
  simpa [eqThmOf, List.map_reverse] using hok.2

end Bridge.Close
