/- Bridge.Close.LoopGroup (CLOSE-B): **a fuel loop as ONE group of the record fold.**

The group of `RK.lp nS cj rest res z s iz isu sAux hint` is the loop def `n := loopValX …` (its EMITTED value, `Gen.genDef`'s `Nat.rec`
translation, not the source's `Nat.casesOn` + self-call),
then the aux records of the succ body `s` (`sAux`), then `n.zero` and `n.succ`. The aux records of the zero body
`z` are ordinary groups placed before it. `lp_out` is the group's step:
1. `loop_def_out` adds the def. Its `SuccTyped` comes from `succTyped_fold` (CLOSE-B-LOOPS, a temp model).
2. A nested `rec_fold` adds `sAux` (they call `n`, now present).
3. `loop_eqs_out` adds `n.zero` / `n.succ`.
`lpB` is the group's one Bool check. It takes the table AFTER the group (`tab2`); the fold's table at the group is
`tab2` without the group's names. -/
import Bridge.Close.LoopTemp

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Real.Tiny (natC)

universe w
variable {V : Type w} [SetTheory V]

/-! ## the prelude's loop facts -/

/-- the prelude's `Nat.rec` (the Nat pin's) and `nrec_zero` / `nrec_succ` (`Close.preludeX`) -/
structure LoopPre (env : Env) : Prop where
  nrec : ∃ cR, env.find? (nm2 "Nat" "rec") = some cR ∧ cR.toConstantVal.type.resetMeta = nrecTyD (nm "u") ∧
    cR.toConstantVal.levelParams = [nm "u"]
  zero : ∃ cZ, env.find? (nm "nrec_zero") = some cZ ∧ cZ.toConstantVal.type.resetMeta = nrecZeroStmt
  succ : ∃ cS, env.find? (nm "nrec_succ") = some cS ∧ cS.toConstantVal.type.resetMeta = nrecSuccStmt

theorem LoopPre.extG {env : Env} (h : LoopPre env) {g : List Ent} (hfr : ∀ n ∈ gNames g, env.find? n = none) :
    LoopPre (extG env g) := by
  obtain ⟨⟨c1, f1, r1, l1⟩, ⟨c2, f2, r2⟩, ⟨c3, f3, r3⟩⟩ := h
  exact ⟨⟨c1, find_extG hfr f1, r1, l1⟩, ⟨c2, find_extG hfr f2, r2⟩, ⟨c3, find_extG hfr f3, r3⟩⟩

/-! ## env / list bookkeeping -/

theorem extG_append (env : Env) : ∀ (a b : List Ent), extG env (a ++ b) = extG (extG env a) b
  | [], _ => rfl
  | e :: a, b => extG_append (ext env e.ci) a b

theorem extL_flatten : ∀ (L : List (List Ent)) (env : Env), extL env L = extG env L.flatten
  | [], _ => rfl
  | g :: gs, env => by
    show extL (extG env g) gs = extG env (g ++ gs.flatten)
    rw [extL_flatten gs, extG_append]

theorem gNames_flatten (L : List (List Ent)) : gNames L.flatten = recNames L := by
  rw [recNames_eq]; rfl

theorem mem_defsOf_flatten {L : List (List Ent)} {p : Name × Expr} (h : p ∈ defsOf L.flatten) :
    ∃ g ∈ L, p ∈ defsOf g := by
  obtain ⟨e, he, hep⟩ := List.mem_filterMap.mp h
  obtain ⟨g, hg, heg⟩ := List.mem_flatten.mp he
  exact ⟨g, hg, List.mem_filterMap.mpr ⟨e, heg, hep⟩⟩

/-! ## `kindB` along a list of (non-loop) kinds -/

def allSufK (tabF : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (R : List (List Ent)) : List RK → Bool
  | [] => true
  | x :: xs => kindB (tabB tabF ((x :: xs).map RK.toG)) eqs K sig kf R x && allSufK tabF eqs K sig kf R xs

theorem allSufK_at {tabF : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)}
    {kf : Nat} {R : List (List Ent)} : ∀ {L : List RK}, allSufK tabF eqs K sig kf R L = true →
    ∀ x xs, (x :: xs) <:+ L → kindB (tabB tabF ((x :: xs).map RK.toG)) eqs K sig kf R x = true
  | [], _, _, _, h => by simp at h
  | y :: L, hA, x, xs, h => by
    simp only [allSufK, Bool.and_eq_true] at hA
    rcases List.suffix_cons_iff.mp h with h | h
    · cases h; exact hA.1
    · exact allSufK_at hA.2 x xs h

/-! ## the group's Bool check -/

/-- an aux def of a body is a def of `R`, with a head in `tab` -/
def auxInB (tab : Tab) (R : List (List Ent)) (L : List (Name × Expr)) : Bool :=
  L.all fun p => (match tab p.1 with | some h => h.ps.isEmpty | none => false) && R.any fun g => (defsOf g).contains p

def lpB (tab2 : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (L0 : List (List Ent)) (nS : String) (cj : Nat) (rest : List Sh) (res : Sh) (z s : X) (iz isu : Nat) (sAux : List RK)
    (hint : ReducibilityHint) : Bool :=
  let G := (RK.lp nS cj rest res z s iz isu sAux hint).toG
  let A := tabOff tab2 fun m => (gNames G).contains m
  let Rs := sAux.map RK.toG
  let n := trName nS
  let T := piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)
  let v := loopValX nS cj rest res z s
  let zn := n.str "zero"
  let sn := n.str "succ"
  let Γz := (mv cj (Sh.nt :: rest)).reverse
  let Γs := Sh.nt :: (mv cj (Sh.nt :: rest)).reverse
  -- the loop def at the group's table `A` (`LoopCk`, `loop_def_out`)
  A (nm "Prod") == some GenIte.prodHead && rest.all (fun sh => tyOk A eqs [] K (trS sh) (.sort L1)) &&
  tyOk A eqs [] K (trS res) (.sort L1) && nok sig kf K A eqs (trName nS) iz Γz z && auxInB A L0 (auxRecs sig kf (trName nS) iz Γz z) &&
  tyOk A eqs (Γz.map trS) K (N (trName nS) iz Γz z) (trS res) && decide (cj ≤ rest.length) &&
  EngineLam.wfk (rest.length + 1) (tr z) && !Gen.NoFuel.mentions (rest.length - cj) z &&
  EngineLam.wfk 0 (Gen.lamV (rest.map trS) (tr (zRemap cj rest.length z))) &&
  EngineLam.wfk 0 (Gen.lamV (natC :: piV (rest.map trS) (trS res) :: rest.map trS) (tr (sRemap nS cj rest.length s))) &&
  deqB A eqs K && n != falseName && n != eqName && EngineLam.wfk 0 v && EngineLam.wfk 0 T && ecl v && ecl T &&
  eqs.all (fun p => noC n p.1) &&
  -- the succ body's typing (`succTyped_fold`) and the equations at the table after the group, `tab2`
  (match tab2 n with | some h => h.ps.isEmpty && piV h.Ts h.B == T && headSc h | none => true) &&
  letFree T && decide (gNames G).Nodup && Rs.all (fun g => g.all (hdB tab2)) && allSufK tab2 eqs K sig kf Rs sAux &&
  tab2 (nm "Prod") == some GenIte.prodHead && nok sig kf K tab2 eqs (trName nS) isu Γs s &&
  tyOk tab2 eqs (Γs.map trS) K (N (trName nS) isu Γs s) (trS res) && auxInB tab2 Rs (auxRecs sig kf (trName nS) isu Γs s) &&
  EngineLam.wfk (rest.length + 2) (tr s) && !Gen.NoFuel.mentions (rest.length - cj + 1) s && noC n (tr (sRemap nS cj rest.length s)) &&
  noCs (fun m => (recNames Rs).contains m) (tr (sRemap nS cj rest.length s)) && deqB tab2 eqs K &&
  rest.all (fun sh => tyOk tab2 eqs [] K (trS sh) (.sort L1)) && tyOk tab2 eqs [] K (trS res) (.sort L1) &&
  nok sig kf K tab2 eqs (trName nS) iz Γz z && tyOk tab2 eqs (Γz.map trS) K (N (trName nS) iz Γz z) (trS res) &&
  tab2 zn == none && tab2 sn == none &&
  sc (rest.length + 1) (N (trName nS) iz Γz z) && sc (rest.length + 2) (N (trName nS) isu Γs s) &&
  zn != falseName && zn != eqName && sn != falseName && sn != eqName &&
  EngineLam.wfk 0 (stmtZ nS cj rest res z iz) && EngineLam.wfk 0 (stmtS nS cj rest res s isu) &&
  ecl (stmtZ nS cj rest res z iz) && ecl (stmtS nS cj rest res s isu) && eqs.all (fun p => noC zn p.1 && noC sn p.1)

/-! ## the group's step -/

/-- the pd-style δ of a body's aux defs, from table heads and δ of `R`'s defs -/
theorem adel_of {env : Env} {M : Model V env} {tab : Tab} (htab : TabOk M tab) {R : List (List Ent)}
    (hd : ∀ g ∈ R, ∀ p ∈ defsOf g, env.find? p.1 ≠ none → ∀ φ ρ, Denotes M.cval env φ ρ p.2 (M.cval p.1 φ))
    {L : List (Name × Expr)} (h : auxInB tab R L = true) : Del M L := by
  intro p hp
  have hp' := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true] at hp'
  obtain ⟨hh, hr⟩ := hp'
  cases ht : tab p.1 with
  | none => rw [ht] at hh; cases hh
  | some h =>
    rw [ht] at hh
    have hps : h.ps = [] := List.isEmpty_iff.mp hh
    have hs := htab _ _ ht
    have dC : ∀ φ ρ, Denotes M.cval env φ ρ (.const p.1 []) (M.cval p.1 φ) := fun φ ρ => by
      have := hs.den φ ρ [] (by rw [hps]; rfl)
      rwa [hps] at this
    obtain ⟨g, hgL, hpg⟩ := List.any_eq_true.mp hr
    exact ⟨dC, fun φ ρ => hd g hgL p (List.elem_iff.mp hpg) (const_found (dC φ ρ)) φ ρ⟩

theorem lp_toG (nS : String) (cj : Nat) (rest : List Sh) (res : Sh) (z s : X) (iz isu : Nat) (sAux : List RK) (hint : ReducibilityHint) :
    (RK.lp nS cj rest res z s iz isu sAux hint).toG =
      .d (trName nS) (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) (loopValX nS cj rest res z s) hint ::
        ((sAux.map RK.toG).flatten ++
          [.t ((trName nS).str "zero") (stmtZ nS cj rest res z iz) (.bvar 0),
           .t ((trName nS).str "succ") (stmtS nS cj rest res s isu) (.bvar 0)]) := by
  rw [RK.toG]

/-- **the loop group's step** -/
theorem lp_out {env : Env} {M : Model V env} {ds : Array Declaration} {eqs : List (Expr × Expr)} {K : Nat}
    {sig : String → Option (List Sh × Sh)} {kf : Nat} (L0 : List (List Ent)) (tab2 : Tab)
    (nS : String) (cj : Nat) (rest : List Sh) (res : Sh) (z s : X) (iz isu : Nat) (sAux : List RK) (hint : ReducibilityHint)
    (hB : BB eqs L0 M) (hLP : LoopPre env) (hst : Stores ds env)
    (hdeq : ∀ t ∈ deqThms, ∃ v, Declaration.thmDecl ⟨t.n, [], t.stmt⟩ v ∈ ds)
    (htab : TabOk M (tabOff tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m))
    (hfr : ∀ n ∈ gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG, env.find? n = none)
    (hx : lpB tab2 eqs K sig kf L0 nS cj rest res z s iz isu sAux hint = true) :
    StepOut (tabOff tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m) eqs M
      (RK.lp nS cj rest res z s iz isu sAux hint).toG := by
  -- names
  let G := (RK.lp nS cj rest res z s iz isu sAux hint).toG
  let Rs := sAux.map RK.toG
  let n := trName nS
  let T := piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)
  let v := loopValX nS cj rest res z s
  let zn := n.str "zero"
  let sn := n.str "succ"
  let A := tabOff tab2 fun m => (gNames G).contains m
  have hG : G = .d n T v hint :: (Rs.flatten ++ [.t zn (stmtZ nS cj rest res z iz) (.bvar 0),
      .t sn (stmtS nS cj rest res s isu) (.bvar 0)]) := lp_toG nS cj rest res z s iz isu sAux hint
  have hGn : gNames G = n :: (recNames Rs ++ [zn, sn]) := by
    rw [hG]; simp [gNames, Ent.name, ← gNames_flatten]
  simp only [lpB, Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hx
  obtain ⟨hPrA, hTA, hresA, hokzA, hdelzB, htyzA, hcj, hwz, hmz, hwZ, hwS, hdqA, hnF, hnE, hw, hwT, he, heT, hnoCn, hhN,
    hlT, hndG, hhdRs, hallRs, hPr2, hoks, htys, hauxB, hws, hms, hnoN, hnoR, hdq2, hT2, hres2, hokz2, htyz2, hz0, hs0,
    hscz, hscs, hzF, hzE, hsF, hsE, hwZs, hwSs, heZ, heS, hnoCzs⟩ := hx
  have hndG' : (gNames G).Nodup := hndG
  rw [hGn] at hndG'
  obtain ⟨hnI, hnd1⟩ := List.nodup_cons.mp hndG'
  have hnR : n ∉ recNames Rs := fun h => hnI (List.mem_append_left _ h)
  have hnz : n ≠ zn := fun h => hnI (List.mem_append_right _ (by simp [h]))
  have hns : n ≠ sn := fun h => hnI (List.mem_append_right _ (by simp [h]))
  have hndR : (recNames Rs).Nodup := (List.nodup_append.mp hnd1).1
  have hzsR : zn ∉ recNames Rs ∧ sn ∉ recNames Rs ∧ zn ≠ sn := by
    have h2 := (List.nodup_append.mp hnd1).2
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := h2.2; first | exact this zn h zn (by simp) rfl | exact this h (by simp)
    · have := h2.2; first | exact this sn h sn (by simp) rfl | exact this h (by simp)
    · have := h2.1; simp [h] at this
  obtain ⟨hzR, hsR, hzs⟩ := hzsR
  have hmemG : ∀ m, m ∈ gNames G ↔ m = n ∨ m ∈ recNames Rs ∨ m = zn ∨ m = sn := by
    intro m; rw [hGn]; simp
  have hfrN : env.find? n = none := hfr n ((hmemG n).mpr (.inl rfl))
  have hfrR : ∀ m ∈ recNames Rs, env.find? m = none := fun m hm => hfr m ((hmemG m).mpr (.inr (.inl hm)))
  have hfz : env.find? zn = none := hfr zn ((hmemG zn).mpr (.inr (.inr (.inl rfl))))
  have hfs : env.find? sn = none := hfr sn ((hmemG sn).mpr (.inr (.inr (.inr rfl))))
  obtain ⟨hb, hd⟩ := hB
  obtain ⟨cC, hfC, hrC, hlC⟩ := hb.fC
  obtain ⟨⟨cR, hfR, hrmR, hlpR⟩, ⟨cZ, hfZ, hrmZ⟩, ⟨cS, hfS, hrmS⟩⟩ := hLP
  have deqOk : ∀ {tab : Tab} {ds' : Array Declaration}, deqB tab eqs K = true → (∀ x ∈ ds, x ∈ ds') →
      DeqOk ds' tab eqs := fun hq hsub t ht => by
    have := List.all_eq_true.mp hq t ht
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    obtain ⟨w, hw⟩ := hdeq t ht
    exact ⟨⟨w, hsub _ hw⟩, tyOk_sound h1, tyOk_sound h2, tyOk_sound h3⟩
  -- the succ body is typed at every `ih` (temp model)
  have hkeyRs : KeyUniq Rs := keyUniq_of hndR
  have hS : SuccTyped M nS cj rest res s := by
    refine succTyped_fold tab2 v hint sAux hb hst (deqOk hdq2 fun _ h => h) ?_ (fun h ht => ?_) hfrN hnF hnE hwT heT
      hlT hnoCn hfrR (List.nodup_cons.mpr ⟨hnR, hndR⟩) hkeyRs (fun g hg e he => ?_) (allSufK_at hallRs) hPr2 hoks
      htys (fun p hp => ?_)
      (fun φ T hT => ?_) hcj hws hms hnoN hnoR
    · refine tabOk_sub htab fun m hd hm => ?_
      simp only [tabOff] at hm ⊢
      by_cases hc : (m == n || (recNames Rs).contains m) = true
      · rw [ite_eq_left hc] at hm; cases hm
      · rw [ite_eq_right hc] at hm
        have hmz : m ≠ zn := fun e => by rw [e, hz0] at hm; cases hm
        have hms : m ≠ sn := fun e => by rw [e, hs0] at hm; cases hm
        rw [ite_eq_right (fun h => by
          have h' := (hmemG m).mp (List.contains_iff_mem.mp h)
          simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
          rcases h' with h' | h' | h' | h'
          · exact hc (.inl h')
          · exact hc (.inr h')
          · exact hmz h'
          · exact hms h')]
        exact hm
    · rw [ht] at hhN
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hhN
      exact ⟨hhN.1.1, hhN.1.2, hhN.2⟩
    · have h := hhdRs g hg e he
      simp only [hdB, Bool.and_eq_true] at h
      refine ⟨h.1, ?_⟩
      cases e with
      | d k T v hint =>
        intro hd ht
        have h1 := h.2
        simp only [ht, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h1
        exact ⟨h1.1.1, h1.1.2, h1.2⟩
      | t n s pf => simpa using h.2
    · have hp' := List.all_eq_true.mp hauxB p hp
      simp only [Bool.and_eq_true] at hp'
      obtain ⟨hh, hr⟩ := hp'
      refine ⟨?_, ?_⟩
      · cases ht : tab2 p.1 with
        | none => rw [ht] at hh; cases hh
        | some h => rw [ht] at hh; exact ⟨h, rfl, List.isEmpty_iff.mp hh⟩
      · obtain ⟨g, hg, hpg⟩ := List.any_eq_true.mp hr
        exact ⟨g, hg, List.elem_iff.mp hpg⟩
    · obtain ⟨sh, hsh, rfl⟩ := List.mem_map.mp hT
      exact (closed_ty1 hb.hP hb.hnat htab hb.heqs φ (GenNorm.sc_trS sh) (hTA sh hsh)).imp fun A h => h.1
  -- 1. the loop def
  have c : LoopCk M A eqs sig kf K nS cj rest res z s (nm "u") cR cC iz :=
    ⟨hPrA, hfC, hlC, hfR, hrmR, hlpR, hTA, hresA, hokzA, adel_of htab hd hdelzB, htyzA, hcj, hwz, hmz, hwZ, hwS, hS⟩
  obtain ⟨M1, hP1, hnat1, htab1, heqs1, hsame1, htr1, hδ1⟩ :=
    loop_def_out hb.hP hb.hnat htab hb.heqs hst (deqOk hdqA fun _ h => h) c hint hfrN hnF hnE hw hwT he heT hnoCn
  have hfr1 : ∀ m ∈ gNames [Ent.d n T v hint], env.find? m = none := fun m hm => by
    simp [gNames, Ent.name] at hm; rw [hm]; exact hfrN
  have hb1 : Base eqs M1 := base_ext hb hfr1 hP1 hnat1 heqs1 htr1
  have hst1 : Stores (pushG ds [Ent.d n T v hint]) (extG env [Ent.d n T v hint]) :=
    stores_extG hst hfr1 (by simp [gNames]) (fun e he => by simp at he; rw [he]; exact hlT)
  have hneR : ∀ m ∈ recNames Rs, m ≠ n := fun m hm e => hnR (e ▸ hm)
  have hfrIn : ∀ m ∈ recNames Rs, (extG env [Ent.d n T v hint]).find? m = none := fun m hm => by
    rw [find_extG_ne (by simp [gNames, Ent.name]; exact hneR m hm)]; exact hfrR m hm
  have htabIn : TabOk M1 (tabB tab2 Rs) := by
    intro m hd hm
    simp only [tabB, tabOff] at hm
    by_cases hc : (recNames Rs).contains m = true
    · rw [ite_eq_left hc] at hm; cases hm
    · rw [ite_eq_right hc] at hm
      by_cases e : m = n
      · subst e
        rw [hm] at hhN
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hhN
        refine headSem_defn hst1 M1 ⟨v, hint, ?_⟩ hhN.2
        rw [hhN.1.1, hhN.1.2]; exact mem_pushG (List.mem_singleton_self _)
      · refine htab1 m hd ?_
        have hmz : m ≠ zn := fun e => by rw [e, hz0] at hm; cases hm
        have hms : m ≠ sn := fun e => by rw [e, hs0] at hm; cases hm
        show (if (gNames G).contains m = true then none else tab2 m) = some hd
        rw [ite_eq_right (fun h => by
          rcases (hmemG m).mp (List.contains_iff_mem.mp h) with h' | h' | h' | h'
          · exact e h'
          · exact hc (List.contains_iff_mem.mpr h')
          · exact hmz h'
          · exact hms h')]
        exact hm
  -- 2. the aux records of the succ body
  have hB1 : BB eqs Rs M1 := ⟨hb1, fun g hg p hp hf => by
    refine absurd (hfrIn p.1 (List.mem_flatMap.mpr ⟨g, hg, ?_⟩)) hf
    obtain ⟨e, he, hep⟩ := List.mem_filterMap.mp hp
    refine List.mem_map.mpr ⟨e, he, ?_⟩
    cases e with
    | d k T v hint => simp only [Option.some.injEq] at hep; rw [← hep]; rfl
    | t n s pf => simp at hep⟩
  obtain ⟨M2, hst2, hB2, htab', hsame2, htr2, hδ2⟩ := rec_fold tab2 (BB eqs Rs) Rs (pushG ds [Ent.d n T v hint])
    (fun g gs hsuf ds' env' M' hstM hsub hB htab hfrg => by
      obtain ⟨S, hS, e⟩ := suffix_map RK.toG hsuf
      match S, hS, e with
      | x :: xs, hS, e =>
        simp only [List.map_cons, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact bb_step hkeyRs (hsuf.mem List.mem_cons_self) hB hfrg
          (kind_step x (allSufK_at hallRs x xs hS) hstM
            (fun t ht => (hdeq t ht).imp fun w hw => hsub _ (mem_pushG_ds hw)) hB htab hfrg))
    (fun g hg e he => by
      have h := hhdRs g hg e he
      simp only [hdB, Bool.and_eq_true] at h
      refine ⟨h.1, ?_⟩
      cases e with
      | d k T v hint =>
        intro hd ht
        have h1 := h.2
        simp only [ht, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h1
        exact ⟨h1.1.1, h1.1.2, h1.2⟩
      | t n s pf => simpa using h.2)
    Rs (List.suffix_refl _) M1 hst1 (fun _ h => h) hB1 htabIn hfrIn hndR
  have eT : tabB tab2 [] = tab2 := by funext m; simp [tabB, tabOff, recNames]
  rw [eT] at htab'
  obtain ⟨hb2, hd2⟩ := hB2
  let env2 := extL (extG env [Ent.d n T v hint]) Rs
  have hfr12 : ∀ m ∈ gNames Rs.flatten, (extG env [Ent.d n T v hint]).find? m = none := fun m hm =>
    hfrIn m (by rwa [gNames_flatten] at hm)
  have hLP2 : LoopPre env2 := by
    show LoopPre (extL (extG env [Ent.d n T v hint]) Rs)
    rw [extL_flatten]
    exact (LoopPre.extG ⟨⟨cR, hfR, hrmR, hlpR⟩, ⟨cZ, hfZ, hrmZ⟩, ⟨cS, hfS, hrmS⟩⟩ hfr1).extG hfr12
  obtain ⟨⟨cR2, hfR2, hrmR2, hlpR2⟩, ⟨cZ2, hfZ2, hrmZ2⟩, ⟨cS2, hfS2, hrmS2⟩⟩ := hLP2
  obtain ⟨cC2, hfC2, -, hlC2⟩ := hb2.fC
  have htr02 : ∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M2.cval env2 φ ρ e x :=
    fun φ ρ e x h => htr2 φ ρ e x (htr1 φ ρ e x h)
  have hsame02 : ∀ m, m ∉ gNames G → M2.cval m = M.cval m := fun m hm => by
    have h1 : m ∉ recNames Rs := fun h => hm ((hmemG m).mpr (.inr (.inl h)))
    have h2 : m ∉ gNames [Ent.d n T v hint] := fun h => by
      simp [gNames, Ent.name] at h; exact hm ((hmemG m).mpr (.inl h))
    rw [hsame2 m h1, hsame1 m h2]
  -- 3. the equations
  have c2 : LoopCk M2 tab2 eqs sig kf K nS cj rest res z s (nm "u") cR2 cC2 iz :=
    ⟨hPr2, hfC2, hlC2, hfR2, hrmR2, hlpR2, hT2, hres2, hokz2,
      Del_mono htr02 (fun p hp => hsame02 p.1 (fun hm => by
        have hdz := adel_of htab hd hdelzB p hp
        exact absurd (const_found (hdz.1 (fun _ => 0) (fun _ => empty))) (by rw [hfr p.1 hm]; simp)))
        (adel_of htab hd hdelzB),
      htyz2, hcj, hwz, hmz, hwZ, hwS, SuccTyped.mono hb.hP hb.hnat htab hb.heqs hTA hresA htr02 hS⟩
  have hfn2 : env2.find? n = some (Ent.d n T v hint).ci := by
    rw [find_extL_ne Rs _ hnR]
    show (ext env (Ent.d n T v hint).ci).find? (Ent.d n T v hint).ci.name = _
    rw [find_ext]; simp
  have hδ2n : ∀ φ ρ, Denotes M2.cval env2 φ ρ v (M2.cval n φ) := fun φ ρ => by
    rw [hsame2 n hnR]
    exact htr2 φ ρ _ _ (hδ1 (n, v) (by simp [defsOf]; exact ⟨rfl, rfl⟩) φ ρ)
  have q : LoopEq M2 tab2 eqs sig kf K nS cj rest res z s (Ent.d n T v hint).ci cZ2 cS2 iz isu :=
    ⟨hfn2, rfl, hδ2n, hfZ2, hrmZ2, hfS2, hrmS2, hb2.hEq, hoks, adel_of htab' hd2 hauxB, htys, hws, hms, hscz, hscs⟩
  have hfz2 : env2.find? zn = none := by
    rw [find_extL_ne Rs _ hzR, find_extG_ne (by simp [gNames, Ent.name]; exact Ne.symm hnz)]; exact hfz
  have hfs2 : env2.find? sn = none := by
    rw [find_extL_ne Rs _ hsR, find_extG_ne (by simp [gNames, Ent.name]; exact Ne.symm hns)]; exact hfs
  obtain ⟨M3, hP3, hnat3, htab3, heqs3, hsame3, htr3, -⟩ := loop_eqs_out hb2.hP hb2.hnat htab' hb2.heqs hst2
    (deqOk hdq2 fun x h => mem_recDs (mem_pushG_ds h)) c2 q zn sn (.bvar 0) (.bvar 0) hfz2 hfs2 (Ne.symm hzs)
    hzF hzE hsF hsE hwZs hwSs heZ heS hnoCzs
  -- the group
  have eenv : extG env G = extG env2 [.t zn (stmtZ nS cj rest res z iz) (.bvar 0), .t sn (stmtS nS cj rest res s isu) (.bvar 0)] := by
    show extG env G = extG (extL (extG env [Ent.d n T v hint]) Rs) _
    rw [hG, extL_flatten]
    show extG (ext env (Ent.d n T v hint).ci) (Rs.flatten ++ _) = _
    rw [extG_append]; rfl
  unfold StepOut
  rw [eenv]
  refine ⟨M3, hP3, hnat3, tabOk_sub htab3 fun m hd hm => ?_, heqs3, fun m hm => ?_,
    fun φ ρ e x h => htr3 φ ρ e x (htr02 φ ρ e x h), fun p hp φ ρ => ?_⟩
  · simp only [tabOff] at hm
    by_cases hc : (gNames G).contains m = true
    · rw [ite_eq_left hc] at hm; cases hm
    · rw [ite_eq_right hc] at hm; exact hm
  · have h3 : m ∉ gNames [Ent.t zn (stmtZ nS cj rest res z iz) (.bvar 0), Ent.t sn (stmtS nS cj rest res s isu) (.bvar 0)] :=
      fun h => by simp [gNames, Ent.name] at h; exact hm ((hmemG m).mpr (.inr (.inr h)))
    rw [hsame3 m h3, hsame02 m hm]
  · have hnot : ∀ m, m = n ∨ m ∈ recNames Rs →
        m ∉ gNames [Ent.t zn (stmtZ nS cj rest res z iz) (.bvar 0), Ent.t sn (stmtS nS cj rest res s isu) (.bvar 0)] := by
      intro m hm h
      simp [gNames, Ent.name] at h
      rcases hm with hm | hm <;> rcases h with h | h
      · exact hnz (hm.symm.trans h)
      · exact hns (hm.symm.trans h)
      · exact hzR (h ▸ hm)
      · exact hsR (h ▸ hm)
    rw [lp_toG] at hp
    simp only [defsOf, List.filterMap_cons, List.filterMap_append, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · rw [hsame3 n (hnot n (.inl rfl))]; exact htr3 φ ρ _ _ (hδ2n φ ρ)
    · obtain ⟨g, hg, hpg⟩ := mem_defsOf_flatten (show p ∈ defsOf Rs.flatten from hp)
      have hpR : p.1 ∈ recNames Rs := by
        obtain ⟨e, he, hep⟩ := List.mem_filterMap.mp hpg
        refine List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨e, he, ?_⟩⟩
        cases e with
        | d k T v hint => simp only [Option.some.injEq] at hep; rw [← hep]; rfl
        | t n s pf => simp at hep
      rw [hsame3 p.1 (hnot p.1 (.inr hpR))]
      exact htr3 φ ρ _ _ (hδ2 g hg p hpg φ ρ)
    · simp at hp

end Bridge.Close
