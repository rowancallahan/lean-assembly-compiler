/- Bridge.Close.ProgCkSplit (PROGCK-ALT-B): `ProgCk` without its prefix-table conjunct.

`ProgCk` checks every record at the table of the names present so far (`allSuf`). Here that conjunct is replaced by
* `FullOk`: every record passes its check at the FULL program table (non-loop: `kindB`; loop: `lpB`, with what it
  reads off the names of the records after it), the form the generic typing lemmas (`inferN`) give; and
* `DFOrder`: the records' read-sets are in deps-first order (`Close.Prefix.DF`).
`progCk_of`: `ProgCk' ∧ FullOk ∧ DFOrder → ProgCk`, so `close_frag` / `close_prog` run on these. -/
import Bridge.Close.Prefix
import Bridge.Close.Final

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-- `ProgCk0` without `allSuf` (INTEGRATOR: follows ALT-A3's `ProgCk0`, 7 conjuncts) -/
def ProgCk0' (K kf : Nat) (o : List (String × X × X)) : Bool :=
  let R := groupsOf kf o
  let tabF := closeTab (Gen.progHeadsF kf o)
  decide (recNames R).Nodup &&
  o.all shapeB &&
  (Gen.fragThms kf o).all (fun t => t.ok tabF Gen.fragEqs K) && Gen.progOkB kf o && GenMain.sigFlatB o &&
  Gen.kbOkB tabF (Gen.fragThms kf o)

/-- `ProgCk` without `allSuf` -/
def ProgCk' (K kf : Nat) (o : List (String × X × X)) : Bool :=
  o.all (fun e => defNameB e.1) && ProgCk0' K kf o

/-- a loop group at the full table, reading nothing of the records after it -/
def LpFull (tabF : Tab) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat) (R : List (List Ent))
    (x : RK) (S : List RK) : Prop :=
  match x with
  | .lp nS rest res z s iz isu sAux hint => lpB tabF Gen.fragEqs K sig kf R nS rest res z s iz isu sAux hint = true ∧
      LpAv (fun n => (recNames (S.map RK.toG)).contains n) sig kf nS rest res z s iz isu sAux hint
  | _ => True

/-- **every record's check at the FULL program table** -/
def FullOk (K kf : Nat) (o : List (String × X × X)) : Prop :=
  (∀ x ∈ genClose kf o, x.isLp = false →
    kindB (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K (sigOf o) kf (groupsOf kf o) x = true) ∧
  ∀ x S, (x :: S) <:+ genClose kf o → LpFull (closeTab (Gen.progHeadsF kf o)) K (sigOf o) kf (groupsOf kf o) x S

/-- **deps-first order of the records' read-sets**, with the external names off the record names -/
def DFOrder (kf : Nat) (o : List (String × X × X)) : Prop :=
  ∃ ext : Name → Prop, DF ext (RK.reads (sigOf o) kf) (fun x => gNames x.toG) (genClose kf o) ∧
    ∀ n, ext n → n ∉ recNames (groupsOf kf o)

theorem lpAt_of_lpFull {tabF : Tab} {K : Nat} {sig : String → Option (List Sh × Sh)} {kf : Nat}
    {R : List (List Ent)} {x : RK} {S : List RK} (h : LpFull tabF K sig kf R x S) :
    lpAt tabF Gen.fragEqs K sig kf R x S = true := by
  cases x with
  | lp => exact lpAt_of_full h.1 h.2
  | _ => rfl

/-- **`ProgCk0` from `ProgCk0'` and ANY proof of the `allSuf` conjunct** (`allSuf_of_order` here, or ALT-C's
`allSuf_prog`) -/
theorem progCk0_of_allSuf {K kf : Nat} {o : List (String × X × X)} (h : ProgCk0' K kf o = true)
    (hall : allSuf (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K (sigOf o) kf (groupsOf kf o) (genClose kf o) = true) :
    ProgCk0 K kf o = true := by
  simp only [ProgCk0', Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  simp only [ProgCk0, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨h1, hall⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

theorem nodup_of_progCk0' {K kf : Nat} {o : List (String × X × X)} (h : ProgCk0' K kf o = true) :
    (recNames (groupsOf kf o)).Nodup := by
  simp only [ProgCk0', Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1.1.1

/-- **`ProgCk0` from the full-table checks and the order** -/
theorem progCk0_of {K kf : Nat} {o : List (String × X × X)} (h : ProgCk0' K kf o = true) (hf : FullOk K kf o)
    (hd : DFOrder kf o) : ProgCk0 K kf o = true := by
  obtain ⟨ext, hdf, hext⟩ := hd
  exact progCk0_of_allSuf h (allSuf_of_order (genClose kf o) ext hf.1 (fun x S hs => lpAt_of_lpFull (hf.2 x S hs))
    hdf (nodup_of_progCk0' h) hext)

theorem progCk_of_allSuf {K kf : Nat} {o : List (String × X × X)} (h : ProgCk' K kf o = true)
    (hall : allSuf (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K (sigOf o) kf (groupsOf kf o) (genClose kf o) = true) :
    ProgCk K kf o = true := by
  simp only [ProgCk', Bool.and_eq_true] at h
  simp only [ProgCk, Bool.and_eq_true]
  exact ⟨h.1, progCk0_of_allSuf h.2 hall⟩

/-- **`ProgCk` from the full-table checks and the order** -/
theorem progCk_of {K kf : Nat} {o : List (String × X × X)} (h : ProgCk' K kf o = true) (hf : FullOk K kf o)
    (hd : DFOrder kf o) : ProgCk K kf o = true := by
  simp only [ProgCk', Bool.and_eq_true] at h
  simp only [ProgCk, Bool.and_eq_true]
  exact ⟨h.1, progCk0_of h.2 hf hd⟩

/-- `ProgCkN` without `allSuf` -/
def ProgCkN' (K kf : Nat) (o : List (String × X × X)) : Bool :=
  (renDom o).all (fun n => !builtins.contains n) && ProgCk0' K kf (renameProg o)

theorem progCkN_of_allSuf {K kf : Nat} {o : List (String × X × X)} (h : ProgCkN' K kf o = true)
    (hall : allSuf (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs K (sigOf (renameProg o)) kf
      (groupsOf kf (renameProg o)) (genClose kf (renameProg o)) = true) : ProgCkN K kf o = true := by
  simp only [ProgCkN', Bool.and_eq_true] at h
  simp only [ProgCkN, Bool.and_eq_true]
  exact ⟨h.1, progCk0_of_allSuf h.2 hall⟩

theorem progCkN_of {K kf : Nat} {o : List (String × X × X)} (h : ProgCkN' K kf o = true)
    (hf : FullOk K kf (renameProg o)) (hd : DFOrder kf (renameProg o)) : ProgCkN K kf o = true := by
  simp only [ProgCkN', Bool.and_eq_true] at h
  simp only [ProgCkN, Bool.and_eq_true]
  exact ⟨h.1, progCk0_of h.2 hf hd⟩

end Bridge.Close
