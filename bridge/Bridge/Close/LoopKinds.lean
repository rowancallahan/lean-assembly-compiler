/- Bridge.Close.LoopKinds (CLOSE-B-LOOPS): **the two loop groups as fold steps with ONE Bool check each.**

* `LoopBase env`: the stored `Nat.rec` (pinned), `nrec_zero`, `nrec_succ`; `loopBase_extG`; `preLoopB` / `loopBase_of`.
* `ldB` / `ld_step`: the loop def group `[.d n T v hint]`. The step also returns `SuccTyped` of the new model
  (derived by `succTyped_fold` in the old one), which `le_step` needs: carry it in the fold's invariant with
  `SuccTyped.mono`.
* `leB` / `le_step`: the equations group `[.t n.zero stmtZ _, .t n.succ stmtS _]`. -/
import Bridge.Close.LoopTemp
import Bridge.Close.Lists

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Real.Tiny (natC succC)

universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-! ## the prelude facts of the loop steps -/

structure LoopBase (env : Env) : Prop where
  fR : ∃ (cR : ConstantInfo) (ru : Name), env.find? (nm2 "Nat" "rec") = some cR ∧
    cR.toConstantVal.type.resetMeta = nrecTyD ru ∧ cR.toConstantVal.levelParams = [ru]
  fZ : ∃ cZ : ConstantInfo, env.find? (nm "nrec_zero") = some cZ ∧ cZ.toConstantVal.type.resetMeta = nrecZeroStmt
  fS : ∃ cS : ConstantInfo, env.find? (nm "nrec_succ") = some cS ∧ cS.toConstantVal.type.resetMeta = nrecSuccStmt

theorem loopBase_extG {g : List Ent} (h : LoopBase env) (hfr : ∀ n ∈ gNames g, env.find? n = none) :
    LoopBase (extG env g) := by
  obtain ⟨⟨cR, ru, f1, r1, l1⟩, ⟨cZ, f2, r2⟩, ⟨cS, f3, r3⟩⟩ := h
  exact ⟨⟨cR, ru, find_extG hfr f1, r1, l1⟩, ⟨cZ, find_extG hfr f2, r2⟩, ⟨cS, find_extG hfr f3, r3⟩⟩

/-- the prelude stores `nrec_zero` and `nrec_succ` at their `preludeX` statements (`Nat.rec` is the Nat pin's) -/
def preLoopB (pre : Array Declaration) : Bool :=
  preThmB pre (nm "nrec_zero") nrecZeroStmt && preThmB pre (nm "nrec_succ") nrecSuccStmt

theorem preThm_stored {pre : Array Declaration} (hst : Stores pre env) {n : Name} {stmt : Expr}
    (h : preThmB pre n stmt = true) : ∃ c, env.find? n = some c ∧ c.toConstantVal.type.resetMeta = stmt := by
  obtain ⟨d, hd, hp⟩ := Array.any_eq_true'.mp h
  match d, hd, hp with
  | .thmDecl cv v, hd, hp =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨c, hf, -, han⟩ := hst _ hd cv rfl
    exact ⟨c, hp.1 ▸ hf, by rw [han, hp.2]⟩

theorem natRecA_ty : natRecA.toConstantVal.type.resetMeta = nrecTyD BasisDSL.uN ∧
    natRecA.toConstantVal.levelParams = [BasisDSL.uN] ∧ natRecA.name = nm2 "Nat" "rec" := by
  decide +kernel


/-- **`LoopBase` of an accepted prelude** holding the Nat pin and passing `preLoopB` -/
theorem loopBase_of (V : Type w) [SetTheory V] {pins : List NatOpPinSet} {pre : Array Declaration}
    (acc : Cached.checkDecls .verified pins pre = .ok env) {block : List ConstantInfo} {nP : Nat}
    (hmem : Declaration.indDecl block nP ∈ pre) (hpin : basisPinHit block = some .natK)
    (h : preLoopB pre = true) : LoopBase env := by
  simp only [preLoopB, Bool.and_eq_true] at h
  have hst := stores_of_accepted V acc
  have hR := NatLit.checkDecls_step_mem V acc hmem natRecA (NatLit.natPin_step hpin natRecA (by
    show natRecA ∈ [natA, natZeroA, natSuccA, natRecA]; simp))
  have hf := Cached.find?_of_mem_nodup hR.2 hR.1
  rw [natRecA_ty.2.2] at hf
  exact ⟨⟨natRecA, _, hf, natRecA_ty.1, natRecA_ty.2.1⟩, preThm_stored hst h.1, preThm_stored hst h.2⟩

/-! ## Bool pieces -/

/-- each aux def is a def of `L0` with a level-free head in `tab` (CLOSE-B's `pd` pattern) -/
def auxB (tab : Tab) (L0 : List (List Ent)) (ps : List (Name × Expr)) : Bool :=
  ps.all fun p => (match tab p.1 with | some h => h.ps.isEmpty | none => false) &&
    L0.any (fun g => (defsOf g).contains p)

theorem del_of_auxB {M : Model V env} {tab : Tab} {L0 : List (List Ent)} {ps : List (Name × Expr)}
    (h : auxB tab L0 ps = true) (htab : TabOk M tab)
    (hd : ∀ g ∈ L0, ∀ p ∈ defsOf g, env.find? p.1 ≠ none → ∀ φ ρ, Denotes M.cval env φ ρ p.2 (M.cval p.1 φ)) :
    Del M ps := by
  intro p hp
  have hh := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true] at hh
  obtain ⟨hh, hr⟩ := hh
  cases ht : tab p.1 with
  | none => rw [ht] at hh; cases hh
  | some hd' =>
    rw [ht] at hh
    have hps : hd'.ps = [] := List.isEmpty_iff.mp hh
    have hs := htab _ _ ht
    have dC : ∀ φ ρ, Denotes M.cval env φ ρ (.const p.1 []) (M.cval p.1 φ) := fun φ ρ => by
      have := hs.den φ ρ [] (by rw [hps]; rfl)
      rwa [hps] at this
    obtain ⟨g, hgL, hpg⟩ := List.any_eq_true.mp hr
    exact ⟨dC, fun φ ρ => hd g hgL p (List.elem_iff.mp hpg) (const_found (dC φ ρ)) φ ρ⟩

theorem deqOk_of {ds : Array Declaration} {tab : Tab} {eqs : List (Expr × Expr)} {K : Nat}
    (hdq : deqB tab eqs K = true) (hdeq : ∀ t ∈ deqThms, ∃ v, Declaration.thmDecl ⟨t.n, [], t.stmt⟩ v ∈ ds) :
    DeqOk ds tab eqs := fun t ht => by
  have := List.all_eq_true.mp hdq t ht
  simp only [Bool.and_eq_true] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  exact ⟨hdeq t ht, tyOk_sound h1, tyOk_sound h2, tyOk_sound h3⟩

/-- the Bool part of `LoopCk` (both groups), at the table `tab` -/
def loopCkB (tab : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (L0 : List (List Ent)) (nS : String) (rest : List Sh) (res : Sh) (z s : X) : Bool :=
  tab (nm "Prod") == some GenIte.prodHead && deqB tab eqs K &&
  rest.all (fun sh => tyOk tab eqs [] K (trS sh) (.sort L1)) && tyOk tab eqs [] K (trS res) (.sort L1) &&
  nok sig kf K tab eqs (Sh.nt :: rest).reverse z &&
  auxB tab L0 (auxRecs sig kf (Sh.nt :: rest).reverse z) &&
  tyOk tab eqs ((Sh.nt :: rest).reverse.map trS) K (N (Sh.nt :: rest).reverse z) (trS res) &&
  -- `z` does not mention the fuel; the minors are closed
  EngineLam.wfk rest.length (tr z) &&
  EngineLam.wfk 0 (Gen.lamV (rest.map trS) (tr (zRemap rest.length z))) &&
  EngineLam.wfk 0 (Gen.lamV (natC :: piV (rest.map trS) (trS res) :: rest.map trS) (tr (sRemap nS rest.length s)))

theorem loopCk_of {M : Model V env} {tab : Tab} {eqs : List (Expr × Expr)} {K : Nat}
    {sig : String → Option (List Sh × Sh)} {kf : Nat} {L0 : List (List Ent)} {nS : String} {rest : List Sh}
    {res : Sh} {z s : X} (hx : loopCkB tab eqs K sig kf L0 nS rest res z s = true) (hb : Base eqs M)
    (hL : LoopBase env) (htab : TabOk M tab)
    (hd : ∀ g ∈ L0, ∀ p ∈ defsOf g, env.find? p.1 ≠ none → ∀ φ ρ, Denotes M.cval env φ ρ p.2 (M.cval p.1 φ))
    (hS : SuccTyped M nS rest res s) :
    ∃ (ru : Name) (cR cC : ConstantInfo), LoopCk M tab eqs sig kf K nS rest res z s ru cR cC := by
  simp only [loopCkB, Bool.and_eq_true, and_assoc, beq_iff_eq, List.all_eq_true] at hx
  obtain ⟨hPr, -, hT, hres, hokz, hauxz, htyz, hwz, hwZ, hwS⟩ := hx
  obtain ⟨cC, hfC, -, hlC⟩ := hb.fC
  obtain ⟨cR, ru, hfR, hrR, hlR⟩ := hL.fR
  exact ⟨ru, cR, cC, hPr, hfC, hlC, hfR, hrR, hlR, hT, hres, hokz, del_of_auxB hauxz htab hd, htyz, hwz, hwZ, hwS, hS⟩

/-! ## the loop def group -/

/-- the loop def group -/
def ldG (nS : String) (rest : List Sh) (res : Sh) (z s : X) (hint : ReducibilityHint) : List Ent :=
  [.d (trName nS) (piV ((Sh.nt :: rest).map trS) (trS res)) (loopValX nS rest res z s) hint]
/-- the loop equations group -/
def leG (nS : String) (rest : List Sh) (res : Sh) (z s : X) : List Ent :=
  [.t ((trName nS).str "zero") (stmtZ nS rest res z) (.bvar 0),
   .t ((trName nS).str "succ") (stmtS nS rest res s) (.bvar 0)]

/-- the check of the loop def group. `tab`: the fold's table at the group; `tabS`, `Ls`: the table and the record
kinds (deps first) for the succ body's aux defs, used to derive `SuccTyped` (`succTyped_fold`) -/
def ldB (tabS tab : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (L0 : List (List Ent)) (nS : String) (rest : List Sh) (res : Sh) (z s : X) (Ls : List RK) : Bool :=
  let n := trName nS
  let T := piV ((Sh.nt :: rest).map trS) (trS res)
  let v := loopValX nS rest res z s
  let R := Ls.map RK.toG
  let Γs := Sh.nt :: (Sh.nt :: rest).reverse
  let s' := tr (sRemap nS rest.length s)
  loopCkB tab eqs K sig kf L0 nS rest res z s &&
  n != falseName && n != eqName && EngineLam.wfk 0 v && EngineLam.wfk 0 T && ecl v && ecl T &&
  eqs.all (fun p => noC n p.1) &&
  -- `SuccTyped`, at `tabS`
  deqB tabS eqs K &&
  (match tabS n with | some h => h.ps.isEmpty && piV h.Ts h.B == T && headSc h | none => true) && letFree T &&
  decide (n :: recNames R).Nodup && R.all (fun g => g.all (hdB tabS)) && allSuf tabS eqs K sig kf R Ls &&
  tabS (nm "Prod") == some GenIte.prodHead && nok sig kf K tabS eqs Γs s &&
  tyOk tabS eqs (Γs.map trS) K (N Γs s) (trS res) && auxB tabS R (auxRecs sig kf Γs s) &&
  EngineLam.wfk (rest.length + 1) (tr s) && noC n s' && noCs (fun m => (recNames R).contains m) s'

/-- **the loop def step**, with `SuccTyped` of the new model -/
theorem ld_step' {M : Model V env} {tabS tab : Tab} {eqs : List (Expr × Expr)} {K : Nat}
    {sig : String → Option (List Sh × Sh)} {kf : Nat} {L0 : List (List Ent)} {nS : String} {rest : List Sh}
    {res : Sh} {z s : X} {Ls : List RK} (hint : ReducibilityHint)
    (hx : ldB tabS tab eqs K sig kf L0 nS rest res z s Ls = true) (hb : Base eqs M)
    {ds : Array Declaration} (hst : Stores ds env)
    (hdeq : ∀ t ∈ deqThms, ∃ v, Declaration.thmDecl ⟨t.n, [], t.stmt⟩ v ∈ ds) (hL : LoopBase env)
    (hd : ∀ g ∈ L0, ∀ p ∈ defsOf g, env.find? p.1 ≠ none → ∀ φ ρ, Denotes M.cval env φ ρ p.2 (M.cval p.1 φ))
    (htab : TabOk M tab)
    (htabS : TabOk M (tabOff tabS fun m => m == trName nS || (recNames (Ls.map RK.toG)).contains m))
    (hfr : ∀ n ∈ gNames (ldG nS rest res z s hint), env.find? n = none)
    (hfrS : ∀ m ∈ recNames (Ls.map RK.toG), env.find? m = none) :
    ∃ M2 : Model V (extG env (ldG nS rest res z s hint)),
      (CvalParams M2 ∧ natLitSupported (extG env (ldG nS rest res z s hint)) = true ∧ TabOk M2 tab ∧ EqsOk M2 eqs ∧
      (∀ m, m ∉ gNames (ldG nS rest res z s hint) → M2.cval m = M.cval m) ∧
      (∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M2.cval (extG env (ldG nS rest res z s hint)) φ ρ e x) ∧
      ∀ p ∈ defsOf (ldG nS rest res z s hint),
        ∀ φ ρ, Denotes M2.cval (extG env (ldG nS rest res z s hint)) φ ρ p.2 (M2.cval p.1 φ)) ∧
      SuccTyped M2 nS rest res s := by
  have hfn : env.find? (trName nS) = none := hfr _ (by simp [ldG, gNames, Ent.name])
  simp only [ldB, Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    decide_eq_true_eq] at hx
  obtain ⟨hck, hnF, hnE, hw, hwT, he, heT, hnoC, hdqS, hhN, hlT, hnd, hhd, hall, hPrS, hoks, htys, hauxS, hws, hnoN,
    hnoR⟩ := hx
  have hdq : deqB tab eqs K = true := by
    simp only [loopCkB, Bool.and_eq_true, and_assoc] at hck; exact hck.2.1
  have hS : SuccTyped M nS rest res s :=
    succTyped_fold tabS (loopValX nS rest res z s) hint Ls hb hst (deqOk_of hdqS hdeq) htabS
      (fun h ht => by
        simp only [ht, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hhN
        exact ⟨hhN.1.1, hhN.1.2, hhN.2⟩)
      hfn hnF hnE hwT heT hlT hnoC hfrS hnd (keyUniq_of (List.nodup_cons.mp hnd).2)
      (fun g hg e he' => by
        have h := hhd g hg e he'
        simp only [hdB, Bool.and_eq_true] at h
        refine ⟨h.1, ?_⟩
        cases e with
        | d k T v hint =>
          intro hd' ht
          have h1 := h.2
          simp only [ht, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h1
          exact ⟨h1.1.1, h1.1.2, h1.2⟩
        | t n s pf => simpa using h.2)
      (fun x xs hsuf => allSuf_at hall hsuf) hPrS hoks htys
      (fun p hp => by
        have hh := List.all_eq_true.mp hauxS p hp
        simp only [Bool.and_eq_true] at hh
        obtain ⟨hh, hr⟩ := hh
        obtain ⟨g, hgL, hpg⟩ := List.any_eq_true.mp hr
        refine ⟨?_, g, hgL, List.elem_iff.mp hpg⟩
        cases ht : tabS p.1 with
        | none => rw [ht] at hh; cases hh
        | some h => rw [ht] at hh; exact ⟨h, rfl, List.isEmpty_iff.mp hh⟩)
      hws hnoN hnoR
  obtain ⟨ru, cR, cC, c⟩ := loopCk_of hck hb hL htab hd hS
  obtain ⟨M2, h1, h2, h3, h4, h5, h6, h7⟩ := loop_def_out hb.hP hb.hnat htab hb.heqs hst (deqOk_of hdq hdeq) c hint
    hfn hnF hnE hw hwT he heT hnoC
  exact ⟨M2, ⟨h1, h2, h3, h4, h5, h6, h7⟩, SuccTyped.mono hb.hP hb.hnat htab hb.heqs c.hT c.hres h6 hS⟩

/-- **the loop def step**, as `StepOut` -/
theorem ld_step {M : Model V env} {tabS tab : Tab} {eqs : List (Expr × Expr)} {K : Nat}
    {sig : String → Option (List Sh × Sh)} {kf : Nat} {L0 : List (List Ent)} {nS : String} {rest : List Sh}
    {res : Sh} {z s : X} {Ls : List RK} (hint : ReducibilityHint)
    (hx : ldB tabS tab eqs K sig kf L0 nS rest res z s Ls = true) (hb : Base eqs M)
    {ds : Array Declaration} (hst : Stores ds env)
    (hdeq : ∀ t ∈ deqThms, ∃ v, Declaration.thmDecl ⟨t.n, [], t.stmt⟩ v ∈ ds) (hL : LoopBase env)
    (hd : ∀ g ∈ L0, ∀ p ∈ defsOf g, env.find? p.1 ≠ none → ∀ φ ρ, Denotes M.cval env φ ρ p.2 (M.cval p.1 φ))
    (htab : TabOk M tab)
    (htabS : TabOk M (tabOff tabS fun m => m == trName nS || (recNames (Ls.map RK.toG)).contains m))
    (hfr : ∀ n ∈ gNames (ldG nS rest res z s hint), env.find? n = none)
    (hfrS : ∀ m ∈ recNames (Ls.map RK.toG), env.find? m = none) :
    StepOut tab eqs M (ldG nS rest res z s hint) := by
  obtain ⟨M2, h, -⟩ := ld_step' hint hx hb hst hdeq hL hd htab htabS hfr hfrS
  exact ⟨M2, h⟩

/-! ## the loop equations group -/

def leB (tab : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (L0 : List (List Ent)) (nS : String) (rest : List Sh) (res : Sh) (z s : X) : Bool :=
  let n := trName nS
  let zn := n.str "zero"
  let sn := n.str "succ"
  let Γs := Sh.nt :: (Sh.nt :: rest).reverse
  loopCkB tab eqs K sig kf L0 nS rest res z s &&
  -- the loop def is a δ-valued def of `L0` with a level-free head
  auxB tab L0 [(n, loopValX nS rest res z s)] &&
  nok sig kf K tab eqs Γs s && auxB tab L0 (auxRecs sig kf Γs s) &&
  tyOk tab eqs (Γs.map trS) K (N Γs s) (trS res) && EngineLam.wfk (rest.length + 1) (tr s) &&
  sc (rest.length + 1) (N (Sh.nt :: rest).reverse z) && sc (rest.length + 2) (N Γs s) &&
  sn != zn && zn != falseName && zn != eqName && sn != falseName && sn != eqName &&
  EngineLam.wfk 0 (stmtZ nS rest res z) && EngineLam.wfk 0 (stmtS nS rest res s) &&
  ecl (stmtZ nS rest res z) && ecl (stmtS nS rest res s) && eqs.all (fun p => noC zn p.1 && noC sn p.1)

/-- **the loop equations step** -/
theorem le_step {M : Model V env} {tab : Tab} {eqs : List (Expr × Expr)} {K : Nat}
    {sig : String → Option (List Sh × Sh)} {kf : Nat} {L0 : List (List Ent)} {nS : String} {rest : List Sh}
    {res : Sh} {z s : X} (hx : leB tab eqs K sig kf L0 nS rest res z s = true) (hb : Base eqs M)
    {ds : Array Declaration} (hst : Stores ds env)
    (hdeq : ∀ t ∈ deqThms, ∃ v, Declaration.thmDecl ⟨t.n, [], t.stmt⟩ v ∈ ds) (hL : LoopBase env)
    (hd : ∀ g ∈ L0, ∀ p ∈ defsOf g, env.find? p.1 ≠ none → ∀ φ ρ, Denotes M.cval env φ ρ p.2 (M.cval p.1 φ))
    (htab : TabOk M tab) (hS : SuccTyped M nS rest res s)
    (hfr : ∀ n ∈ gNames (leG nS rest res z s), env.find? n = none) :
    StepOut tab eqs M (leG nS rest res z s) := by
  have hfz : env.find? ((trName nS).str "zero") = none := hfr _ (by simp [leG, gNames, Ent.name])
  have hfs : env.find? ((trName nS).str "succ") = none := hfr _ (by simp [leG, gNames, Ent.name])
  simp only [leB, Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true] at hx
  obtain ⟨hck, hn, hoks, hauxs, htys, hws, hscz, hscs, hzs, hzF, hzE, hsF, hsE, hwZ, hwS, heZ, heS, hnoC⟩ := hx
  have hdq : deqB tab eqs K = true := by
    simp only [loopCkB, Bool.and_eq_true, and_assoc] at hck; exact hck.2.1
  obtain ⟨ru, cR, cC, c⟩ := loopCk_of hck hb hL htab hd hS
  obtain ⟨hkn, hδ⟩ := del_of_auxB hn htab hd _ List.mem_cons_self
  obtain ⟨cZ, hfZ, hrZ⟩ := hL.fZ
  obtain ⟨cS, hfS, hrS⟩ := hL.fS
  have q : LoopEq M tab eqs sig kf K nS rest res z s cZ cS :=
    ⟨hkn, hδ, hfZ, hrZ, hfS, hrS, hb.hEq, hoks, del_of_auxB hauxs htab hd, htys, hws, hscz, hscs⟩
  exact loop_eqs_out hb.hP hb.hnat htab hb.heqs hst (deqOk_of hdq hdeq) c q _ _ _ _ hfz hfs hzs hzF hzE hsF hsE
    hwZ hwS heZ heS (fun p hp => by simpa using hnoC p hp)

end Bridge.Close
