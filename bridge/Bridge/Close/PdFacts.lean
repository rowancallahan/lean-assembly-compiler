/- Bridge.Close.PdFacts (PROGCK-ALT-A): the structural inputs of `PdDefOk` on the renamed program: a plain body of
`renameProg o` has no `Nat.casesOn`, is shaped (at any `kf` where `progOkB` holds), and `tr b` / `N … b` are scoped. -/
import Bridge.Close.FullPdIt
import Bridge.Close.AtOk
import Bridge.Gen.ProgMono
import Bridge.Close.NokComplete
import Bridge.Gen.ShapeB
import Bridge.Gen.EmitScope
import Bridge.Gen.RenProg

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

theorem scX_renX_pd (D : List String) : ∀ (k : Nat) (x : X), Gen.EmitScope.scX k (renX D x) = Gen.EmitScope.scX k x
  | k, .bv _ => rfl
  | k, .c _ _ => rfl
  | k, .nat _ => rfl
  | k, .app f a => by simp [renX, Gen.EmitScope.scX, scX_renX_pd D k f, scX_renX_pd D k a]
  | k, .lam t b => by simp [renX, Gen.EmitScope.scX, scX_renX_pd D k t, scX_renX_pd D (k + 1) b]
  | k, .pi t b => by simp [renX, Gen.EmitScope.scX, scX_renX_pd D k t, scX_renX_pd D (k + 1) b]
  | k, .lt _ t v b => by simp [renX, Gen.EmitScope.scX, scX_renX_pd D k t, scX_renX_pd D k v, scX_renX_pd D (k + 1) b]

theorem noLoop_noNC {b : X} (hl : ∀ ls Mo fi z T s, b ≠ .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s))
    {res : Sh} (h : GenR.noNC b = true ∨ ∃ M i z T s,
      b = .app (.app (.app (.app (.c "Nat.casesOn" [1]) (.lam M (shTy res))) (.bv i)) z) (.lam T s)) :
    GenR.noNC b = true := by
  rcases h with h | ⟨M, i, z, T, s, rfl⟩
  · exact h
  · exact absurd rfl (hl _ _ _ _ _ _)

/-- **the scoping and `noNC` inputs** of `PdDefOk` for a plain def of the renamed program -/
theorem pd_scope {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    {n : String} {ty val : X} (he : (n, ty, val) ∈ renameProg o) {ps : List Sh} {res : Sh} {b : X}
    (hs : sigTy ty = some (ps, res)) (hb : strip ps.length val = some b)
    (hl : ∀ ls Mo fi z T s, b ≠ .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s)) :
    GenR.noNC b = true ∧ EngineLam.wfk ps.length (tr b) = true := by
  obtain ⟨-, hres⟩ := Gen.ProgAll.emitXs_names h
  have hD : ∀ m ∈ renDom o, ExprSpec.reserved m = false := fun m hm => by
    obtain ⟨e, he', rfl⟩ := List.mem_map.1 (List.mem_filter.1 hm).1
    exact hres e he'
  obtain ⟨⟨n0, ty0, v0⟩, h0, he0⟩ := List.mem_map.1 he
  simp only [Prod.mk.injEq] at he0
  obtain ⟨-, rfl, rfl⟩ := he0
  -- the renamed def's form gives `noNC`
  obtain ⟨ps1, res1, b1, hcl1, hty1, hv1, hb1⟩ := Gen.ShapeB.Form_ren hD (Gen.ShapeB.emitXs_form h _ h0)
  simp only at hty1 hv1
  rw [hty1, Gen.ShapeB.sigTy_piX' _ _ hcl1] at hs
  simp only [Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
  have hbb : b = b1 := by
    rw [hv1] at hb
    have := Gen.ShapeB.strip_lamX' b1 (ps1.map shTy)
    simp only [List.length_map] at this
    rw [this] at hb; exact (Option.some.inj hb).symm
  subst hbb
  refine ⟨noLoop_noNC hl hb1, ?_⟩
  -- scoping from the original def
  obtain ⟨ps0, res0, b0, hcl0, hty0, hv0, -⟩ := Gen.ShapeB.emitXs_form h _ h0
  simp only at hty0 hv0
  have hs0 : sigTy ty0 = some (ps0, res0) := by rw [hty0]; exact Gen.ShapeB.sigTy_piX' res0 ps0 hcl0
  have hs0' : sigTy (renX (renDom o) ty0) = some (ps0, res0) := by
    rw [hty0, Gen.ShapeB.renX_piX' hD, renX_shTy hD]; exact Gen.ShapeB.sigTy_piX' res0 ps0 hcl0
  rw [hty1, Gen.ShapeB.sigTy_piX' _ _ hcl1] at hs0'
  simp only [Option.some.injEq, Prod.mk.injEq] at hs0'; obtain ⟨hp, -⟩ := hs0'; subst hp
  have hb0' : strip ps1.length v0 = some b0 := by
    rw [hv0]; simpa using Gen.ShapeB.strip_lamX' b0 (ps1.map shTy)
  rw [strip_renX, hb0'] at hb
  simp only [Option.map_some, Option.some.injEq] at hb
  subst hb
  rw [Gen.EmitScope.tr_wfk, scX_renX_pd, ← Gen.EmitScope.tr_wfk]
  exact Gen.EmitScope.emitXs_scope h _ h0 ps1 res0 b0 hs0 hb0'

/-- **the body is shaped**, from `progOkB` -/
theorem pd_xsh {kf : Nat} {o : List (String × X × X)} (hp : Gen.progOkB kf o = true)
    {n : String} {ty val : X} (he : (n, ty, val) ∈ o) {ps : List Sh} {res : Sh} {b : X}
    (hs : sigTy ty = some (ps, res)) (hb : strip ps.length val = some b) :
    xsh (sigOf o) kf ps.reverse b = some res := by
  simp only [Gen.progOkB, Bool.and_eq_true, List.all_eq_true] at hp
  have := hp.1.1.1 _ he
  simp only [Gen.entryOkB, hs, hb, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

/-- **`N` is scoped** -/
theorem pd_wfkN {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) {kf : Nat}
    (hp : Gen.progOkB kf (renameProg o) = true)
    {n : String} {ty val : X} (he : (n, ty, val) ∈ renameProg o) {ps : List Sh} {res : Sh} {b : X}
    (hs : sigTy ty = some (ps, res)) (hb : strip ps.length val = some b) (hnc : GenR.noNC b = true) (d : Name) (q : Nat) :
    EngineLam.wfk ps.length (N d q ps.reverse b) = true := by
  have := NokC.wfkN (Gen.RenProg.emitXs_sig_res_ren h) (pd_xsh hp he hs hb) hnc (d := d) (p := q)
  simpa using this

/-- a fuel bound covering every signature shape of a program -/
def sigFuel (o : List (String × X × X)) : Nat :=
  (o.map fun e => match sigTy e.2.1 with
    | some (ps, res) => ((res :: ps).map fun s => 3 * pc s + 4).sum
    | none => 0).sum

theorem le_sum_of_mem {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h; simp only [List.sum_cons]; omega

/-- **the fuel bound** for every def's shapes -/
theorem sigFuel_le {o : List (String × X × X)} {n : String} {ty val : X} (he : (n, ty, val) ∈ o)
    {ps : List Sh} {res : Sh} (hs : sigTy ty = some (ps, res)) : ∀ s ∈ res :: ps, 3 * pc s + 4 ≤ sigFuel o := by
  intro s hsm
  have h1 : 3 * pc s + 4 ≤ ((res :: ps).map fun s => 3 * pc s + 4).sum :=
    le_sum_of_mem (List.mem_map.2 ⟨s, hsm, rfl⟩)
  exact Nat.le_trans h1 (le_sum_of_mem (List.mem_map.2 ⟨(n, ty, val), he, by simp only [hs]⟩))

/-- the `nok` and `tyOk` inputs of `PdDefOk` (from NOK-COMPLETE / ENTRY-SRC) -/
def PdNokTy (K kf : Nat) (o : List (String × X × X)) : Prop :=
  ∀ (n : String) (ty val : X) (ps : List Sh) (res : Sh) (b : X), (n, ty, val) ∈ o →
    sigTy ty = some (ps, res) → strip ps.length val = some b → GenR.noNC b = true →
    nok (sigOf o) kf K (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs (trName n) 0 ps.reverse b = true ∧
    tyOk (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs (ps.reverse.map trS) K (N (trName n) 0 ps.reverse b)
      (trS res) = true

/-- **`PdDefOk` from `nok`/`tyOk`**, everything else discharged for an `emitXs`-accepted program -/
theorem pdDefs {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    (hnt : Ev2 fun K kf => PdNokTy K kf (renameProg o)) : Ev2 fun K kf => PdDefOk K kf (renameProg o) := by
  obtain ⟨kf1, hpr⟩ := Gen.ProgMono.emitXs_ren_prog_ge h
  obtain ⟨kf2, hn⟩ := hnt
  refine ⟨max kf1 kf2, fun kf hkf => ?_⟩
  obtain ⟨K0, hK0⟩ := hn kf (by omega)
  have hp := (hpr kf (by omega)).1
  refine ⟨max K0 (sigFuel (renameProg o)), fun K hK n ty val ps res b he hs hb hl => ?_⟩
  obtain ⟨hnc, hwt⟩ := pd_scope h he hs hb hl
  obtain ⟨hnok, hty⟩ := hK0 K (by omega) n ty val ps res b he hs hb hnc
  refine ⟨hnc, AT_of_xsh (Gen.RenProg.emitXs_sig_res_ren h) kf _ _ _ (pd_xsh hp he hs hb) hnc kf (Nat.le_refl _),
    fun s hsm => Nat.le_trans (sigFuel_le he hs s hsm) (by omega), hnok, hty, hwt, pd_wfkN h hp he hs hb hnc _ _⟩

/-- **the `.pd` slice from `nok`/`tyOk` alone** -/
theorem pdSlice_emit {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    (hnt : Ev2 fun K kf => PdNokTy K kf (renameProg o)) : Ev2 fun K kf => KindOk K kf (renameProg o) RK.isPd :=
  pdSlice o (pdDefs h hnt)

end Bridge.Close

