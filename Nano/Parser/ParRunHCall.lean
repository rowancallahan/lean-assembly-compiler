/- Nano/Parser/ParRunHCall: the call-like heads of a primary (box G, for box B's `HCall`): a call of a FINISHED def and a
prim application reflect ParSpec's `pApp`, given the expression refinement for shorter runs.
`AtomV` / `atomV_run`: an argument-atom segment (leaf, or parenthesised via `prim_paren`) with the spec equation under `VT`. -/
import Nano.Parser.ParRunPrimS
import Nano.Parser.ParRunCallSpec
namespace ParRun
open ParSpec

/-- an argument atom: one value pushed; if it is validated, it is `pAtom` (non-tail) at every fuel ≥ 4·|toks| + 1 -/
def AtomV (cx : Cx) (st st' : St) : Prop :=
  ∃ v, Post st st' st.vals v ∧ st'.toks.length < st.toks.length ∧ ShNN v.sh ∧
    (VT (rows st) v → ∃ ty, TyRel v ty ∧ v.pend = false ∧
      ∀ f, 4 * st.toks.length + 1 ≤ f → pAtom f cx false st.toks st.nx = some (v.toNd, ty, st'.toks, st'.nx))

theorem atomV_run {n : Nat} (hE : ∀ n' < n, ExprSpec n') {st st' : St} {cx : Cx}
    (h : StarN n ([.argAtom], st) ([], st')) (hc : CxRel st cx) (hnn : CxNN st) : AtomV cx st st' := by
  rcases atom_run h with ⟨r, n', ht, rfl, hrun⟩ | ⟨st1, n', _, hl, hrun⟩
  · obtain ⟨v, st2, n2, _, hpost, hltk, hr2, hsh, hsp⟩ :=
      prim_paren (n := n') (md := 0) (ks := []) (fun k hk => hE k (by omega)) hc hnn ht (by simpa [bm] using hrun)
    obtain ⟨_, he⟩ := hr2.nil_inv
    cases he
    refine ⟨v, hpost, hltk, hsh, fun hvt => ?_⟩
    obtain ⟨ty, hty, hpt, _, hp⟩ := hsp hvt
    have key := fun (f : Nat) (hf : 4 * st.toks.length + 1 ≤ f) => show pAtom f cx false st.toks st.nx = some (v.toNd, ty, _, _) by
      have := hp (f + 1) (by omega) (by simp [Gd])
      simp only [tlS_not_one (by omega : (0 : Nat) ≠ 1)] at this
      rw [ht, pApp_paren] at this
      rw [ht]; simpa using this
    exact ⟨ty, hty, hpt.symm.trans ((notail _).2.2 _ _ _ _ (key _ (Nat.le_refl _))), key⟩
  · obtain ⟨_, he⟩ := hrun.nil_inv
    cases he
    obtain ⟨r, v, hlt, hk, hp, hst⟩ := hl.eff
    refine ⟨v, ?_, by rw [hst]; exact hlt, ?_, fun _ => ?_⟩
    · rw [hst]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp; omega, Nat.le_refl _, rfl⟩
    · cases hl with
      | num ht => simp [leaf] at hst; obtain ⟨_, rfl, _⟩ := hst; exact numS_nnt _
      | nil ht => simp [leaf] at hst; obtain ⟨_, rfl, _⟩ := hst; exact fun s h => by cases h; rfl
      | bnew ht => simp [leaf] at hst; obtain ⟨_, rfl, _⟩ := hst; exact fun s h => by cases h; rfl
      | loc ht hbd hlo =>
        unfold locOf at hlo; simp at hlo; subst hlo; simp at hst; obtain ⟨_, rfl, _⟩ := hst
        exact getD_nnt (hnn.1 _ (findB_mem hbd))
      | cst ht hbd hd hj hpar hm =>
        obtain ⟨_, rfl⟩ := mkNode_inv hm; simp at hst; obtain ⟨_, rfl, _⟩ := hst
        exact (hnn.2 _ (defs_sub_rows (List.mem_of_getElem? hj))).1
    · obtain ⟨v', ty, r', hst', hty, hp0, hf⟩ := atomLeaf_spec hc hl false st.nx
      rw [hst] at hst'
      have hv : v' = v := by
        have := congrArg St.vals hst'; simp at this; exact this.symm
      have hr : r' = r := by
        have := congrArg St.toks hst'; simp at this; exact this.symm
      subst hv hr
      refine ⟨ty, hty, hp0, fun f hf' => ?_⟩
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [hst]; exact hf g

/-- `tyMatch` from Par1's argument check -/
theorem tyMatch_of2 {p : Ps} {v : RN} {ty : Ty} (hty : TyRel v ty) (hnb : ty ≠ .bot) (hp : v.pend = false) (hi : p = .inp ↔ v.isInp = true)
    (hok : fitS v.sh (psCode p) = true) : tyMatch p ty = true := by
  rw [hty.shE hnb hp] at hok
  cases p with
  | inp =>
    cases ty with
    | bot => exact absurd rfl hnb
    | inp => rfl
    | lit => have := hi.mp rfl; rw [hty.1] at this; cases this
    | s t => obtain ⟨l, r, rfl⟩ := hty.2.1 (hi.mp rfl); simp [tyS, psCode, fitS, joinS, numJ] at hok
  | fuel =>
    cases ty with
    | bot => exact absurd rfl hnb
    | inp => have := hi.mpr hty.1; cases this
    | lit => rfl
    | s t => simp only [tyS, psCode, fitS] at hok; cases t <;> first | rfl | (simp [joinS, numJ] at hok; done)
  | sh s =>
    cases ty with
    | bot => exact absurd rfl hnb
    | inp => have := hi.mpr hty.1; cases this
    | lit => exact (fitS_match none s).trans hok
    | s t => exact (fitS_match (some t) s).trans hok

theorem rows_eq {st st' : St} (hd : st'.defs = st.defs) (hc : st'.cur = st.cur) : rows st' = rows st := by
  simp [rows, hd, hc]

/-- `k` argument atoms: the values, and (under validation of all of them) `pArgs` for every matching parameter list -/
theorem argsV {N : Nat} (hE : ∀ n' < N, ExprSpec n') {cx : Cx} : ∀ {k m : Nat} {st st' : St}, Atoms k st st' m → m ≤ N →
    CxRel st cx → CxNN st →
    ∃ vs : List RN, vs.length = k ∧ st'.vals = vs.reverse ++ st.vals ∧ st'.binds = st.binds ∧ st'.defs = st.defs ∧ st'.cur = st.cur ∧
      st'.arm = st.arm ∧ st'.all = st.all ∧ st'.out = st.out ∧ st'.toks.length ≤ st.toks.length ∧ st.nx ≤ st'.nx ∧ (∀ v ∈ vs, ShNN v.sh) ∧
      ((∀ v ∈ vs, VT (rows st) v) → ∃ vts : List (RN × Ty), vts.map (·.1) = vs ∧
        (∀ p ∈ vts, TyRel p.1 p.2 ∧ p.2 ≠ .bot ∧ p.1.pend = false) ∧
        ∀ ps, ArgsMatch ps vts → ∀ f, 4 * st.toks.length + 2 ≤ f →
          pArgs f cx ps st.toks st.nx = some (vts.map (fun p => (p.1.toNd, p.2)), st'.toks, st'.nx)) := by
  intro k m st st' h
  induction h with
  | nil st =>
    intro _ _ _
    refine ⟨[], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun v hv => absurd hv (by simp), fun _ => ?_⟩
    refine ⟨[], rfl, fun p hp => absurd hp (by simp), fun ps hps f hf => ?_⟩
    cases hps
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    exact pArgs_nil g cx _ _
  | @cons k st st1 st2 n1 n2 ha _ ih =>
    intro hm hc hnn
    obtain ⟨v, hpo, hlt, hsh, hsp⟩ := atomV_run (fun k hk => hE k (by omega)) ha hc hnn
    have hc1 := CxRel.transport hc hpo.binds hpo.defs hpo.cur hpo.arm
    have hnn1 := CxNN.transport hnn hpo.binds hpo.defs hpo.cur
    obtain ⟨vs, hlen, hvals, hb, hd, hcu, harm, hall, hout, htk, hnx, hshs, hsps⟩ := ih (by omega) hc1 hnn1
    have hrows := rows_eq hpo.defs hpo.cur
    refine ⟨v :: vs, by simp [hlen], by rw [hvals, hpo.vals]; simp, hb.trans hpo.binds, hd.trans hpo.defs, hcu.trans hpo.cur,
      harm.trans hpo.arm, hall.trans hpo.all, hout.trans hpo.out, by omega, Nat.le_trans hpo.nx hnx, ?_, fun hvt => ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hsh
      · exact hshs u hu
    · obtain ⟨ty, hty, hpv, hpa⟩ := hsp (hvt v (by simp))
      obtain ⟨vts, hmap, hfacts, hpargs⟩ := hsps (fun u hu => by rw [hrows]; exact hvt u (by simp [hu]))
      have hf0 := (nobot _).2.2.2 _ _ _ _ (hpa _ (Nat.le_refl _))
      refine ⟨(v, ty) :: vts, by simp [hmap], ?_, fun ps hps f hf => ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hty, hf0, hpv⟩
        · exact hfacts p hp
      · obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        cases hps with
        | cons hm1 hrest =>
          rw [pArgs_cons, hpa g (by omega)]
          simp only [Option.bind_some, hm1, ite_true]
          rw [hpargs _ hrest g (by omega)]
          rfl

theorem primRes_nnt (p : Nat) : (primRes p).nnt = true := by
  unfold primRes; split <;> (try split) <;> (try split) <;> rfl

theorem VT.kids {ds : List DefR} {t a b : Nat} {sh : Option Sh} {pe : Bool} {ks : List RN} (h : VT ds (.mk t a b sh pe ks)) :
    ∀ v ∈ ks, VT ds v := fun _ hv u hu => h u (kid_nodes_sub hv hu)

/-! ### `rd`, `len`, `len'` of a built list -/
theorem toNdL_map {ks : List RN} (h : ∀ v ∈ ks, v.isInp = false) : RN.toNdL ks = ks.map RN.toNd := by
  induction ks with
  | nil => rfl
  | cons k r ih => rw [RN.toNdL_cons, h k (by simp), List.map_cons, ih fun v hv => h v (by simp [hv])]; simp

theorem bltRN_toNd {p : Nat} {ks : List RN} (hp : p = 1 ∨ p = 2 ∨ p = 3) (h : ∀ v ∈ ks, v.isInp = false) :
    (bltRN p ks).toNd = bltNd p (ks.map RN.toNd) := by
  rcases hp with rfl | rfl | rfl <;>
    simp [bltRN, bltNd, RN.toNd_mk, RN.toNdL_cons, RN.isInp, RN.tag, toNdL_map h, show RN.toNdL [] = [] from by rw [RN.toNdL.eq_def]]
theorem bltRN_inp {p : Nat} {ks : List RN} (hp : p = 1 ∨ p = 2 ∨ p = 3) : (bltRN p ks).isInp = false := by
  rcases hp with rfl | rfl | rfl <;> rfl
theorem bltRN_tag {p : Nat} {ks : List RN} (hp : p = 1 ∨ p = 2 ∨ p = 3) : (bltRN p ks).tag ≠ 1 := by
  rcases hp with rfl | rfl | rfl <;> simp [bltRN, RN.tag]
theorem bltRN_pend {p : Nat} {ks : List RN} (hp : p = 1 ∨ p = 2 ∨ p = 3) : (bltRN p ks).pend = false := by
  rcases hp with rfl | rfl | rfl <;> rfl
theorem bltNd_tc (p : Nat) (as : List Nd) : (bltNd p as).tailCont = false := by unfold bltNd; (repeat' split) <;> rfl
theorem bltNd_SP (p : Nat) (as : List Nd) (d : Nat) : (bltNd p as).SP d := by
  unfold bltNd; (repeat' split) <;> first | trivial | exact prim_SP (by decide) _ _

/-- the operands of a prim that takes no input are not the input -/
theorem VT.noInp {ds : List DefR} {q : Nat} {sh : Option Sh} {ks : List RN} (hq : ¬ q < 4) (hv : VT ds (.mk 9 q 0 sh false ks)) : (∀ v ∈ ks, VT ds v) ∧ (∀ v ∈ ks, v.isInp = false) := by
  refine ⟨hv.kids, filter_inp0 ?_⟩
  have := hv.self
  simp only [nodeOK, RN.kids, RN.tag, RN.a, RN.sh] at this
  by_cases hm : (ks.filter RN.isInp).length = 0
  · exact hm
  · simp [hm, hq] at this

/-- its validated operands are not the input -/
theorem bltRN_kids {ds : List DefR} {p : Nat} {ks : List RN} (hb : isBlt p ks) (h : VT ds (bltRN p ks)) :
    (∀ v ∈ ks, VT ds v) ∧ (∀ v ∈ ks, v.isInp = false) := by
  have key := fun q sh (hq : ¬ q < 4) hv => VT.noInp (ds := ds) (ks := ks) (q := q) (sh := sh) hq hv
  rcases hb.1 with rfl | rfl | rfl
  · exact key 6 (some .uw) (by decide) (VT.kids (VT.kids (t := 6) (a := 1) (b := 0) (sh := some .nt) (pe := false) (ks := [.mk 6 1 0 (some .uw) false [.mk 9 6 0 (some .uw) false ks]]) h _ (.head _)) _ (.head _))
  · exact key 7 (some .uw) (by decide) (VT.kids (t := 3) (a := 4) (b := 0) (sh := some .uw) (pe := false) (ks := [.mk 9 7 0 (some .uw) false ks, .mk 6 1 0 (some .uw) false [.mk 1 255 0 none false []]]) h _ (by simp))
  · exact key 6 (some .uw) (by decide) (VT.kids (t := 6) (a := 1) (b := 0) (sh := some .uw) (pe := false) (ks := [.mk 9 6 0 (some .uw) false ks]) h _ (by simp))

/-- a first argument that is a list value is not the input -/
theorem pArgs_inp_none {f t : Nat} {cx : Cx} {ps : List Ps} {ts : List Tok} {nx : Nat} {x} (hp : ps.head? = some .inp)
    (h : pArgs f cx (bltSig t) ts nx = some x) : pArgs f cx ps ts nx = none := by
  obtain ⟨qs, rfl⟩ : ∃ qs, ps = .inp :: qs := by cases ps <;> simp at hp; exact ⟨_, by rw [hp]⟩
  obtain ⟨rs, hr⟩ : ∃ rs, bltSig t = .sh .ls :: rs := by unfold bltSig; split <;> exact ⟨_, rfl⟩
  rw [hr] at h
  cases f with
  | zero => rw [pArgs.eq_1]
  | succ f =>
    rw [pArgs_cons] at h ⊢
    obtain ⟨⟨a, ta, r1, nx1⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    rw [ha]
    simp only [Option.bind_some]
    cases ta <;> simp [tyMatch] at h ⊢

/-- the operands of a prim, as the run checked them, match a parameter list with the prim's shapes -/
theorem argsMatch_pr {q : Nat} {st1 : St} {vs base : List RN} (hlen : vs.length = primAr q)
    (hall : ∀ i, i < vs.length → argOK { st1 with vals := vs.reverse ++ base } (.pr q) i) :
    ∀ (qs : List Ps) (vts : List (RN × Ty)), qs.length = primAr q →
      (∀ i : Nat, i < qs.length → qs[i]?.map psCode = some (primPar q i)) → InpPair qs vs → vts.map (·.1) = vs →
      (∀ p ∈ vts, TyRel p.1 p.2 ∧ p.2 ≠ .bot ∧ p.1.pend = false) → ArgsMatch qs vts := by
  intro qs vts hpl hcode hinp hmap hfacts
  have hlv : vts.length = vs.length := by rw [← hmap]; simp
  refine argsMatch_of _ _ (by omega) fun idx i1 i2 => ?_
  have i3 : idx < vs.length := by omega
  obtain ⟨v, w, hv, hw, hcond⟩ := hall (vs.length - 1 - idx) (by omega)
  have e1 := operand_idx vs base idx i3
  simp only [e1] at hv; cases hv
  have e2 : arity st1 (.pr q) - (vs.length - 1 - idx + 1) = idx := by
    have : arity st1 (.pr q) = primAr q := rfl
    rw [this]; omega
  replace hw : parCode st1 (.pr q) (arity st1 (.pr q) - (vs.length - 1 - idx + 1)) = some w := hw
  rw [e2] at hw
  have hc1 := hcode idx i1
  rw [List.getElem?_eq_getElem i1] at hc1
  simp only [Option.map_some, Option.some.injEq] at hc1
  have e3 : w = psCode qs[idx] := by
    simp only [parCode, Option.some.injEq] at hw; rw [hc1]; exact hw.symm
  subst e3
  have hvi : (vts[idx]).1 = vs[idx] := by
    have := congrArg (fun l => l[idx]?) hmap
    simpa [List.getElem?_eq_getElem i2, List.getElem?_eq_getElem i3] using this
  obtain ⟨f1, f2, f3⟩ := hfacts _ (List.getElem_mem i2)
  rw [hvi] at f1 f3
  exact tyMatch_of2 f1 f2 f3 (by have := hinp.get idx i1 i3; simpa using this) hcond

/-- **prim application** (B's `HCall`, prim-token case) -/
theorem hcall_prim {n : Nat} (hE : ∀ n' < n, ExprSpec n') {md : Nat} {ks : List Frame} {st fin : St} {cx : Cx} {t : Nat} {r : List Tok}
    (h : StarN n (.prim md :: ks, st) ([], fin)) (hc : CxRel st cx) (hnn : CxNN st) (ht : st.toks = .k t :: r) (h1 : 38 < t)
    (h2 : t < 48) : PrimConcl n md ks st fin cx := by
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | n0 + 1, h =>
  obtain ⟨k, st0, hs, hrun⟩ := h.head
  rw [prim_head ht h1 h2] at hs; cases hs
  obtain ⟨ps, hsig, hpl, hcode, hinpi, hnf⟩ := prim_sig h1 h2
  have hrun' : StarN n0 (.args (.pr (t - 38)) (primAr (t - 38)) :: .mkCallN (.pr (t - 38)) st.vals.length :: ks,
      { st with toks := r }) ([], fin) := hrun
  obtain ⟨st1, m, n1, hat, rfl, hk⟩ := args_run _ hrun'
  obtain ⟨vs, hlen, hvals, hb', hd, hcu, harm, hall', hout', htk, hnx, hshs, hsps⟩ :=
    argsV (N := m + n1 + primAr (t - 38) + 1) (fun k hk => hE k (by omega)) hat (by omega)
      (CxRel.transport hc rfl rfl rfl rfl) (CxNN.transport hnn rfl rfl rfl)
  obtain ⟨hall, -, nd, n', hnode, heq, hfin⟩ :=
    call_tail (c := .pr (t - 38)) (as := vs.reverse) (base := st.vals) hvals rfl hk
  have hk0 : ParSpec.fr (place st1 (.pr (t - 38)) - 1) vs.reverse.reverse = vs := by simp only [place, List.reverse_reverse]; exact ParSpec.fr_zero vs
  rw [hk0] at hnode hall hfin
  have hn9 : ¬ 9 < t - 38 := by omega
  have hn15 : ¬ t - 38 = 15 := by omega
  replace hnode : some (if isBlt (t - 38) vs then bltRN (t - 38) vs else RN.mk 9 (t - 38) 0 (some (primRes (t - 38))) false vs) = some nd := by
    simp only [callNode, hn9, hn15, ite_false] at hnode; exact (apply_ite some _ _ _).trans hnode
  simp only [List.length_reverse, List.reverse_reverse, Option.some.injEq] at hnode heq hall hfin
  subst hnode
  have hmG := argsMatch_pr hlen hall
  by_cases hb : isBlt (t - 38) vs
  · -- a list that the program built
    simp only [ite_eq_left hb] at hfin
    have h3 : 38 < t ∧ t < 42 := by have := hb.1; omega
    obtain ⟨w, hw, hsh, hnnt⟩ : ∃ w, w = primRes (t - 38) ∧ (bltRN (t - 38) vs).sh = some w ∧ w.nnt = true := by
      refine ⟨_, rfl, ?_, primRes_nnt _⟩
      rcases hb.1 with e | e | e <;> rw [e] <;> rfl
    refine ⟨bltRN (t - 38) vs, { st1 with vals := bltRN (t - 38) vs :: st.vals, arena := st1.arena ++ callAr st1 (.pr (t - 38)) vs.length vs }, n', by omega, ⟨rfl, hb', hd, hcu, harm, hall', by rw [ht]; simp at htk ⊢; omega, hnx, hout'⟩,
      by rw [ht]; simp at htk ⊢; omega, hfin, (fun s h => by rw [hsh] at h; cases h; exact hnnt), fun hvt => ?_⟩
    obtain ⟨hvk, hni⟩ := bltRN_kids hb hvt
    obtain ⟨vts, hmap, hfacts, hpargs⟩ := hsps hvk
    have hsl : (bltSig t).length = primAr (t - 38) ∧ (∀ i : Nat, i < (bltSig t).length → (bltSig t)[i]?.map psCode = some (primPar (t - 38) i)) ∧
        (∀ q ∈ bltSig t, q ≠ .inp) := by
      have : t = 39 ∨ t = 40 ∨ t = 41 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have hinp : InpPair (bltSig t) vs := inpPair_of _ _ (by omega) fun i i1 i2 => by
      simp [hni _ (List.getElem_mem i2), hsl.2.2 _ (List.getElem_mem i1)]
    have hm := hmG _ vts hsl.1 hsl.2.1 hinp hmap hfacts
    have htn : (bltRN (t - 38) vs).toNd = bltNd (t - 38) (vs.map RN.toNd) := bltRN_toNd hb.1 hni
    refine ⟨.s w, ⟨.inl hsh, fun h => (by rw [bltRN_inp hb.1] at h; cases h), fun h => absurd h (bltRN_tag hb.1)⟩, (by show _ = _; rw [htn, bltRN_pend hb.1]; exact bltNd_tc _ _),
      fun _ => by rw [htn]; exact bltNd_SP _ _ _, fun f hf _ => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hp1 := hpargs (bltSig t) hm g (by rw [ht] at hf; simp at hf ⊢; omega)
    have h4 : ps.head? = some .inp := by
      have := (hinpi 0).mpr ⟨rfl, by omega⟩
      cases ps with
      | nil => simp at this
      | cons q qs => simpa using this
    rw [ht, pApp, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [hsig]
    rw [pArgs_inp_none h4 hp1]
    simp only [ite_eq_left h3]
    rw [hp1]
    simp only [Option.map_some, List.map_map]
    rw [htn, ← hmap, hw]
    simp [Function.comp_def]
  simp only [ite_eq_right hb] at hfin ⊢
  refine ⟨RN.mk 9 (t - 38) 0 (some (primRes (t - 38))) false vs,
    { st1 with vals := RN.mk 9 (t - 38) 0 (some (primRes (t - 38))) false vs :: st.vals, arena := st1.arena ++ callAr st1 (.pr (t - 38)) vs.length vs },
    n', by omega, ⟨rfl, hb', hd, hcu, harm, hall', by rw [ht]; simp at htk ⊢; omega, hnx, hout'⟩,
    by rw [ht]; simp at htk ⊢; omega, hfin, (fun s h => by cases h; exact primRes_nnt _), fun hvt => ?_⟩
  obtain ⟨vts, hmap, hfacts, hpargs⟩ := hsps hvt.kids
  have hinp : InpPair ps vs := prim_inpPair h1 h2 hsig (by omega) hvt.self
  have hm : ArgsMatch ps vts := hmG _ _ hpl hcode hinp hmap hfacts
  have h4 : t - 38 < 4 → ps.head? = some .inp := by
    intro h; have := (hinpi 0).mpr ⟨rfl, h⟩
    cases ps with
    | nil => simp at this
    | cons q qs => simpa using this
  have htn := prim_toNd (p := t - 38) (sh := some (primRes (t - 38))) hinp h4
  refine ⟨.s (primRes (t - 38)), ⟨.inl rfl, by simp [RN.isInp, RN.tag], by simp [RN.tag]⟩, (by show _ = false; rw [htn]; rfl), fun _ => by rw [htn]; exact prim_SP (by omega) _ _, fun f hf _ => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [ht, pApp, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [hsig]
  rw [hpargs ps hm g (by rw [ht] at hf; simp at hf ⊢; omega)]
  simp only [Option.map_some, List.map_map]
  rw [htn, ← hmap]
  simp [Function.comp_def]

/-! ## a conversion between bytes and words -/
theorem oneRN_toNd {s : Sh} {x : RN} (h : x.isInp = false) : (oneRN s x).toNd = .pair [x.toNd] := by
  unfold oneRN; rw [RN.toNd_mk]; simp [RN.toNdL_cons, h, show RN.toNdL [] = [] from by rw [RN.toNdL.eq_def]]
theorem oneRN_inp {s : Sh} {x : RN} : (oneRN s x).isInp = false := by simp [oneRN, RN.isInp, RN.tag]
theorem andRN_toNd {k : Nat} {w : Sh} {z : RN} (hz : z.isInp = false) : (andRN k w z).toNd = .bin 4 z.toNd (.const k.toUInt64) := by
  have hl : (lfRN k).isInp = false := by simp [lfRN, RN.isInp, RN.tag]
  have hl2 : (lfRN k).toNd = .const k.toUInt64 := by simp [lfRN, RN.toNd]
  unfold andRN; rw [RN.toNd_mk]; simp only [RN.toNdL, hz, hl, hl2]; rfl
theorem markRN_node {p : Nat} {x : RN} : (markRN p x).sh = some (markOut p) ∧ (markRN p x).pend = false ∧ (markRN p x).isInp = false ∧
    (markRN p x).tag ≠ 1 ∧ ∀ u ∈ nodes x, u ∈ nodes (markRN p x) := by
  refine ⟨rfl, rfl, oneRN_inp, by simp [markRN, oneRN, RN.tag], fun u hu => ?_⟩
  unfold markRN; refine kid_nodes_sub (List.mem_cons_self ..) ?_
  split
  · exact kid_nodes_sub (List.mem_cons_self ..) (kid_nodes_sub (List.mem_cons_self ..) hu)
  · exact kid_nodes_sub (List.mem_cons_self ..) hu

/-- the rules make the same node, of the same type -/
theorem mark_node {t : Nat} {x : RN} {ty : Ty} (ht : 128 < t ∧ t < 134) (hx : TyRel x ty) (hb : ty ≠ .bot) (hp : x.pend = false) (hs : markK (t - 119) x.sh ≠ 0) :
    mark t x.toNd ty = some ((markRN (t - 119) x).toNd, .s (markOut (t - 119))) := by
  have hn : isNum (tyO x.sh) = true := by
    unfold markK at hs
    split at hs
    · rename_i e; rw [e]; rfl
    · rename_i e; rw [e]; rfl
    · rename_i e; rw [e]; rfl
    · exact absurd rfl hs
  obtain ⟨rfl, hi⟩ := hx.num hb hp hn
  have h1 : (oneRN (markOut (t - 119)) (oneRN .uw (oneRN .uw x))).toNd = hide x.toNd := by rw [oneRN_toNd oneRN_inp, oneRN_toNd oneRN_inp, oneRN_toNd hi]; rfl
  have h2 : ∀ k, (oneRN (markOut (t - 119)) (andRN k .uw x)).toNd = .pair [.bin 4 x.toNd (.const k.toUInt64)] := fun k => by
    rw [oneRN_toNd (by simp [andRN, RN.isInp, RN.tag]), andRN_toNd hi]
  unfold markRN
  have h5 : t = 129 ∨ t = 130 ∨ t = 131 ∨ t = 132 ∨ t = 133 := by omega
  generalize x.sh = s at hs ⊢
  rcases s with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rcases h5 with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hs
    | (rw [ite_eq_left (by rfl), h1]; rfl)
    | (rw [ite_eq_right (by decide), h2]; rfl)

/-- a conversion or `put` of a list element: what the run does first -/
theorem prim_head2 {md t : Nat} {st st0 : St} {r : List Tok} {k : List Frame} (ht : st.toks = .k t :: r) (h1 : 128 < t ∧ t < 135) (hs : stepF (.prim md) st = some (k, st0)) :
    k = [.args (.pr (t - 119)) (primAr (t - 119)), .mkCallN (.pr (t - 119)) st.vals.length] ∧ st0 = { st with toks := r } := by
  cases prim_inv hs with
  | ifs _ ht' => rw [ht] at ht'; cases ht'; omega
  | lets _ ht' => rw [ht] at ht'; cases ht'; omega
  | leaf hl _ => cases hl <;> simp_all <;> omega
  | paren ht' => rw [ht] at ht'; cases ht'; omega
  | self ht' => rw [ht] at ht'; cases ht'
  | call ht' => rw [ht] at ht'; cases ht'
  | primTok ht' _ _ => rw [ht] at ht'; cases ht'; omega
  | mark ht' _ => rw [ht] at ht'; cases ht'; exact ⟨rfl, rfl⟩

/-- `put` of a list element: a UInt64 or a UInt32 -/
theorem hcall_pte {n : Nat} (hE : ∀ n' < n, ExprSpec n') {md : Nat} {ks : List Frame} {st fin : St} {cx : Cx} {r : List Tok}
    (h : StarN n (.prim md :: ks, st) ([], fin)) (hc : CxRel st cx) (hnn : CxNN st) (ht : st.toks = .k 134 :: r) : PrimConcl n md ks st fin cx := by
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | n0 + 1, h =>
  obtain ⟨k, st0, hs, hrun⟩ := h.head
  obtain ⟨rfl, rfl⟩ := prim_head2 ht (by omega) hs
  have hrun' : StarN n0 (.args (.pr 15) 2 :: .mkCallN (.pr 15) st.vals.length :: ks, { st with toks := r }) ([], fin) := hrun
  obtain ⟨st1, m, n1, hat, rfl, hk⟩ := args_run _ hrun'
  obtain ⟨vs, hlen, hvals, hb', hd, hcu, harm, hall', hout', htk, hnx, hshs, hsps⟩ :=
    argsV (N := m + n1 + 2 + 1) (fun k hk => hE k (by omega)) hat (by omega) (CxRel.transport hc rfl rfl rfl rfl) (CxNN.transport hnn rfl rfl rfl)
  obtain ⟨hall, -, nd, n', hnode, heq, hfin⟩ := call_tail (c := .pr 15) (as := vs.reverse) (base := st.vals) hvals rfl hk
  have hk0 : ParSpec.fr (place st1 (.pr 15) - 1) vs.reverse.reverse = vs := by simp only [place, List.reverse_reverse]; exact ParSpec.fr_zero vs
  rw [hk0] at hnode hall hfin
  simp only [List.length_reverse] at hnode heq hall hfin
  have nb : ¬ isBlt 15 vs := fun e => by have := e.1; omega
  simp only [callNode, nb, ite_true, ite_false] at hnode
  split at hnode
  · cases hnode
  rename_i h8
  cases hnode
  refine ⟨_, { st1 with vals := RN.mk 9 4 0 (some .ls) false vs :: st.vals, arena := st1.arena ++ callAr st1 (.pr 15) vs.length vs }, n', by omega, ⟨rfl, hb', hd, hcu, harm, hall', by rw [ht]; simp at htk ⊢; omega, hnx, hout'⟩,
    by rw [ht]; simp at htk ⊢; omega, hfin, (fun s h => by cases h; rfl), fun hvt => ?_⟩
  obtain ⟨hvk, hni⟩ := hvt.noInp (by decide)
  obtain ⟨vts, hmap, hfacts, hpargs⟩ := hsps hvk
  have hinp : InpPair [.sh .ls, .sh .any] vs := inpPair_of _ _ (by rw [hlen]; rfl) fun i i1 i2 => by
    have hv := hni _ (List.getElem_mem i2)
    match i, i1 with
    | 0, _ => simp [hv]
    | 1, _ => simp [hv]
  have hm : ArgsMatch [.sh .ls, .sh .any] vts := argsMatch_pr hlen hall _ _ rfl (fun i hi => by
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl) hinp hmap hfacts
  have htn := prim_toNd (p := 4) (sh := some .ls) hinp (fun h => absurd h (by decide))
  have hl : ((vts.map fun p => (p.1.toNd, p.2)).map (·.2)).getLast? ≠ some (.s .b8) := by
    intro e
    rw [List.map_map, List.getLast?_map] at e
    obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨f1, f2, f3⟩ := hfacts q (List.mem_of_getLast? hq)
    refine h8 ?_
    rw [← hmap, List.getLast?_map, hq]
    simp only [Option.map_some, Option.any_some, beq_iff_eq]
    rw [f1.shE f2 f3, show q.2 = .s .b8 from e]; rfl
  refine ⟨.s .ls, ⟨.inl rfl, by simp [RN.isInp, RN.tag], by simp [RN.tag]⟩, (by show _ = false; rw [htn]; rfl), fun _ => by rw [htn]; exact prim_SP (by decide) _ _, fun f hf _ => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [ht, pApp_pte (hpargs _ hm g (by rw [ht] at hf; simp at hf ⊢; omega)) hl, htn, ← hmap]
  simp [Function.comp_def]

theorem hcall_mark {n : Nat} (hE : ∀ n' < n, ExprSpec n') {md : Nat} {ks : List Frame} {st fin : St} {cx : Cx} {t : Nat} {r : List Tok}
    (h : StarN n (.prim md :: ks, st) ([], fin)) (hc : CxRel st cx) (hnn : CxNN st) (ht : st.toks = .k t :: r) (h1 : 128 < t ∧ t < 134) :
    PrimConcl n md ks st fin cx := by
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | n0 + 1, h =>
  obtain ⟨k, st0, hs, hrun⟩ := h.head
  obtain ⟨rfl, rfl⟩ := prim_head2 ht (by omega) hs
  have ar : primAr (t - 119) = 1 := by
    have : t = 129 ∨ t = 130 ∨ t = 131 ∨ t = 132 ∨ t = 133 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [ar] at hrun
  obtain ⟨st1, m, n1, hat, rfl, hk⟩ := args_run _ hrun
  cases hat with
  | @cons _ _ sta _ m1 m2 ha hrest =>
  cases hrest
  obtain ⟨x, hpo, hlt, -, hsp⟩ := atomV_run (n := m1) (fun k hk => hE k (by omega)) ha (CxRel.transport hc rfl rfl rfl rfl) (CxNN.transport hnn rfl rfl rfl)
  obtain ⟨-, -, nd, n', hnode, heq, hfin⟩ := call_tail (c := .pr (t - 119)) (as := [x]) (base := st.vals) hpo.vals rfl hk
  have hk0 : ParSpec.fr (place st1 (.pr (t - 119)) - 1) [x].reverse = [x] := by simp only [place]; exact ParSpec.fr_zero [x]
  rw [hk0] at hnode hfin
  have nb : ¬ isBlt (t - 119) [x] := fun e => by have := e.1; omega
  have h9 : 9 < t - 119 := by omega
  have h15 : ¬ t - 119 = 15 := by omega
  simp only [callNode, nb, h9, h15, ite_true, ite_false] at hnode
  split at hnode
  case isFalse => cases hnode
  rename_i hsh
  cases hnode
  obtain ⟨q1, q2, q3, q4, q5⟩ := markRN_node (p := t - 119) (x := x)
  have ltk := hpo.toks; have lnx := hpo.nx
  simp only at hlt ltk lnx
  refine ⟨markRN (t - 119) x, { st1 with vals := markRN (t - 119) x :: st.vals, arena := st1.arena ++ callAr st1 (.pr (t - 119)) [x].length [x] }, n', by simp at heq; omega, ⟨rfl, hpo.binds, hpo.defs, hpo.cur, hpo.arm, hpo.all, by rw [ht]; simp; omega, lnx, hpo.out⟩,
    by rw [ht]; simp; omega, hfin, fun s h => (by rw [q1] at h; rw [← Option.some.inj h]; unfold markOut; (split <;> try split) <;> rfl), fun hvt => ?_⟩
  obtain ⟨ty, hty, hp, hf⟩ := hsp (fun u hu => hvt u (q5 u hu))
  have hb : ty ≠ .bot := (nobot _).2.2.2 _ _ _ _ (hf _ (Nat.le_refl _))
  have hm := mark_node h1 hty hb hp hsh
  have hpr : ∃ c, (markRN (t - 119) x).toNd = .pair [c] ∧ (Nd.pair [c]).SP cx.defs.length := by
    unfold mark at hm; repeat' split at hm
    all_goals first | (simp only [Option.some.injEq, Prod.mk.injEq] at hm; exact ⟨_, hm.1.symm, by simp [Nd.SP]⟩) | (simp at hm; done)
  obtain ⟨cs, hcs, hsp1⟩ := hpr
  refine ⟨.s (markOut (t - 119)), ⟨.inl q1, fun h => (by rw [q3] at h; cases h), fun h => absurd h q4⟩, (by show _ = _; rw [hcs, q2]; rfl),
    fun _ => by rw [hcs]; exact hsp1, fun f hf' _ => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hpa := hf g (by rw [ht] at hf'; simp at hf' ⊢; omega)
  simp only at hpa
  rw [ht, pApp]
  simp only [ite_eq_left h1, hpa, Option.bind_some, hm, Option.map_some]

/-! ## call of a finished def -/
theorem findD_rows (st : St) (x : List Nat) :
    findD (rows st) x = if st.cur.name = x then some st.defs.length else findD st.defs x := by
  unfold findD rows
  rw [List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
  rw [List.findIdx?_cons]
  by_cases hd : st.cur.name = x
  · simp [hd]
  · simp only [hd, beq_iff_eq, ite_false, Option.map_map]
    simp only [List.length_append, List.length_singleton]
    cases hf : List.findIdx? (fun d => d.name == x) st.defs.reverse with
    | none => simp
    | some i =>
      have := (List.findIdx?_eq_some_iff_getElem.mp hf).1
      simp at this ⊢; omega

theorem pApp_call {f : Nat} {cx : Cx} {tl : Bool} {x : List Nat} {r : List Tok} {nx : Nat} (henv : findEnv cx.env x = none)
    (hself : ∀ sn sps, cx.self = some (sn, sps) → sn ≠ x) : pApp (f + 1) cx tl (.id x :: r) nx = pCallDef f cx x r nx := by
  rw [pApp]
  simp only [henv]
  cases hs : cx.self with
  | none => rfl
  | some p =>
    obtain ⟨sn, sps⟩ := p
    have := hself sn sps hs
    simp [this]

theorem nodeOK_call {ds : List DefR} {j b : Nat} {sh : Option Sh} {pe : Bool} {kids : List RN} {d : DefR}
    (h : nodeOK ds (RN.mk 8 j b sh pe kids) = true) (hd : ds[j]? = some d) : inpMatch d.params d.ni kids = true := by
  simp only [nodeOK, RN.tag, RN.a, RN.kids, hd] at h
  simp at h
  exact h.2

/-- the counter's argument of a call, if it is not the first one, is a number, a variable or `len'` -/
theorem cntOk_of {j : Nat} {ds : List DefR} {v : RN} {ty : Ty} {r : List (Nd × Ty)} (hv : VT ds v) (h : v.isCnt = true) : cntOk j ((v.toNd, ty) :: r) = true := by
  obtain ⟨t, a, b, sh, pe, ks⟩ := v
  simp only [RN.isCnt, RN.tag, RN.a, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((h | h) | ⟨h, h2⟩) | ⟨h, h2⟩ <;> (have h := of_decide_eq_true h; subst h)
  · rw [RN.toNd_mk]; simp [cntOk]
  · rw [RN.toNd_mk]; simp [cntOk]
  · have h2 := of_decide_eq_true h2; subst h2; rw [toNd_prim1 _ _ _ _ _ (by decide)]; simp [cntOk]
  · simp only [RN.kids] at h2
    unfold RN.isBl at h2; split at h2
    case h_2 => cases h2
    rename_i a1 b1 s1 p1 b2 s2 p2 a3 b3 s3 p3 k3
    have hi : (RN.mk 2 a3 b3 s3 p3 k3).isInp = false := by
      have := ((hv.kids _ (.head _)).kids _ (.head _)).self
      simp only [nodeOK, RN.kids, RN.tag, RN.a, RN.sh] at this
      cases hx : (RN.mk 2 a3 b3 s3 p3 k3).isInp with
      | false => rfl
      | true => simp [List.filter, hx] at this
    simp [RN.toNd_mk, RN.toNdL_cons, hi, cntOk, show RN.toNdL [] = [] from by rw [RN.toNdL.eq_def], show ∀ a b s p k, (RN.mk 6 a b s p k).isInp = false from fun _ _ _ _ _ => rfl,
      show ∀ a b s p k, (RN.mk 9 a b s p k).isInp = false from fun _ _ _ _ _ => rfl]

theorem fr_head {α : Type} {j : Nat} {l : List α} {x : α} (h : l[j]? = some x) : ∃ r, ParSpec.fr j l = x :: r := by
  have hl : j < l.length := by rw [List.getElem?_eq_some_iff] at h; exact h.1
  unfold ParSpec.fr; simp only [show min j (l.length - 1) = j by omega, h]; exact ⟨_, rfl⟩

/-- **call of a finished def** (B's `HCall`, `PrimCase.call`) -/
theorem hcall_def {n : Nat} (hE : ∀ n' < n, ExprSpec n') {md : Nat} {ks : List Frame} {st fin : St} {cx : Cx} {x : List Nat}
    {r : List Tok} {j : Nat} (h : StarN n (.prim md :: ks, st) ([], fin)) (hc : CxRel st cx) (hnn : CxNN st)
    (ht : st.toks = .id x :: r) (hb : findB st.binds x = none) (hj : findD (rows st) x = some j) (hne : j ≠ st.defs.length) :
    PrimConcl n md ks st fin cx := by
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | n0 + 1, h =>
  obtain ⟨k, st0, hs, hrun⟩ := h.head
  have hstep : stepF (.prim md) st = some ([.args (.df j) (arity st (.df j)), .mkCallN (.df j) st.vals.length], { st with toks := r }) := by
    have hj' : findD (rows { st with toks := r }) x = some j := hj
    simp [stepF, ht, hb, hj', hne]
    rfl
  rw [hstep] at hs; cases hs
  -- the callee
  have hcn : st.cur.name ≠ x := by
    intro e; rw [findD_rows, ite_eq_left e] at hj; cases hj; exact hne rfl
  have hjd : findD st.defs x = some j := by rw [findD_rows, ite_eq_right hcn] at hj; exact hj
  have hjlt : j < st.defs.length := findD_lt hjd
  have hdf := hc.defs x
  rw [hjd] at hdf
  obtain ⟨⟨j', di⟩, hfd, hj'⟩ := Option.map_eq_some_iff.mp hdf
  simp only at hj'; subst hj'
  obtain ⟨dR, hrow, hpar, hres, hinv, hcnt⟩ := hc.row x _ di hfd
  have hrows : (rows st)[j']? = some dR := by simp only [rows]; rw [List.getElem?_append_left hjlt]; exact hrow
  have hplen : dR.params.length = di.params.length := by rw [← hpar]; simp
  have har : arity st (.df j') = di.params.length := by simp [arity, hrows, hplen]
  have hrun' : StarN n0 (.args (.df j') di.params.length :: .mkCallN (.df j') st.vals.length :: ks, { st with toks := r }) ([], fin) := by
    rw [← har]; exact hrun
  obtain ⟨st1, m, n1, hat, rfl, hk⟩ := args_run _ hrun'
  obtain ⟨vs, hlen, hvals, hbb, hd, hcu, harm, hall', hout', htk, hnx, hshs, hsps⟩ :=
    argsV (N := m + n1 + di.params.length + 1) (fun k hk => hE k (by omega)) hat (by omega)
      (CxRel.transport hc rfl rfl rfl rfl) (CxNN.transport hnn rfl rfl rfl)
  have hrows1 : (rows st1)[j']? = some dR := by rw [rows_eq hd hcu]; exact hrows
  obtain ⟨hall, hpl, nd, n', hnode, heq, hfin⟩ :=
    call_tail (c := .df j') (as := vs.reverse) (base := st.vals) hvals rfl hk
  have hplc : place st1 (.df j') = dR.kd := by simp [place, hrows1]
  have hcj : place st1 (.df j') - 1 = di.cj := by rw [hplc]; rcases hcnt with ⟨a, b, _⟩ | ⟨a, _⟩ <;> omega
  rw [List.reverse_reverse] at hpl
  rw [hcj, List.reverse_reverse] at hnode hall
  generalize hkd : ParSpec.fr di.cj vs = kids at hnode hall
  have hkl : kids.length = vs.length := by rw [← hkd, ParSpec.fr_length]
  simp only [List.length_reverse, callNode, hrows1, Option.map_some, Option.some.injEq] at hnode heq hall
  subst hnode
  have hmemR : dR ∈ rows st := List.mem_of_getElem? hrows
  refine ⟨RN.mk 8 j' vs.length dR.res false kids,
    { st1 with vals := RN.mk 8 j' vs.length dR.res false kids :: st.vals, arena := _ },
    n', by omega, ⟨rfl, hbb, hd, hcu, harm, hall', by rw [ht]; simp at htk ⊢; omega, hnx, hout'⟩,
    by rw [ht]; simp at htk ⊢; omega, hfin, (hnn.2 _ hmemR).1, fun hvt => ?_⟩
  obtain ⟨vts, hmap, hfacts, hpargs⟩ := hsps (fun v hv => hvt.kids v (by rw [← hkd]; exact ParSpec.fr_mem.2 hv))
  have hlv : vts.length = vs.length := by rw [← hmap]; simp
  have hinp : InpPair di.params kids := def_inpPair hinv (by omega) (nodeOK_call hvt.self hrows)
  have hmap' : (ParSpec.fr di.cj vts).map (·.1) = kids := by rw [← ParSpec.fr_map, hmap, hkd]
  have hfacts' : ∀ p ∈ ParSpec.fr di.cj vts, _ := fun p hp => hfacts p (ParSpec.fr_mem.1 hp)
  generalize hvk : ParSpec.fr di.cj vts = vtk at hmap' hfacts'
  have hlk : vtk.length = kids.length := by rw [← hmap']; simp
  have hm' : ArgsMatch di.params vtk := by
    refine argsMatch_of _ _ (by omega) fun idx i1 i2 => ?_
    have i3 : idx < kids.length := by omega
    obtain ⟨v, w, hv, hw, hcond⟩ := hall (vs.length - 1 - idx) (by omega)
    have e1 := operand_idx kids st.vals idx i3
    rw [hkl] at e1
    simp only [e1] at hv; cases hv
    replace hw : parCode st1 (.df j') (arity st1 (.df j') - (vs.length - 1 - idx + 1)) = some w := hw
    have har1 : arity st1 (.df j') = vs.length := by simp [arity, hrows1, hplen, hlen]
    have e2 : arity st1 (.df j') - (vs.length - 1 - idx + 1) = idx := by rw [har1]; omega
    rw [e2] at hw
    have e3 : w = psCode di.params[idx] := by
      simp only [parCode, hrows1, Option.bind_some] at hw
      have : dR.params[idx]? = some (psCode di.params[idx]) := by rw [← hpar]; simp [i1]
      rw [this] at hw; cases hw; rfl
    subst e3
    have hvi : (vtk[idx]).1 = kids[idx] := by
      have := congrArg (fun l => l[idx]?) hmap'
      simpa [List.getElem?_eq_getElem i2, List.getElem?_eq_getElem i3] using this
    obtain ⟨f1, f2, f3⟩ := hfacts' _ (List.getElem_mem i2)
    rw [hvi] at f1 f3
    exact tyMatch_of2 f1 f2 f3 (by have := hinp.get idx i1 i3; simpa using this) hcond
  have hm : ArgsMatch (ParSpec.mv di.cj di.params) vts := by
    have := hm'.mv (j := di.cj); rw [← hvk, ParSpec.mv_fr] at this; exact this
  have hco : ¬ cntOk di.cj (ParSpec.fr di.cj (vts.map (fun p => (p.1.toNd, p.2)))) = false := by
    by_cases h0 : di.cj = 0
    · simp [h0, cntOk]
    rw [ParSpec.fr_map, hvk]
    have h1 := hpl (by rw [hplc]; rcases hcnt with ⟨_, h2, _⟩ | ⟨h2, _⟩ <;> omega)
    rw [hcj] at h1
    cases hvj : vs[di.cj]? with
    | none => rw [hvj] at h1; cases h1
    | some u =>
      rw [hvj] at h1
      obtain ⟨r', hr'⟩ := fr_head hvj
      rw [hkd, ← hmap'] at hr'
      cases vtk with
      | nil => cases hr'
      | cons q qs =>
        simp only [List.map_cons, List.cons.injEq] at hr'
        rw [List.map_cons, cntOk_of (hvt.kids _ (by rw [hr'.1, ← hkd]; exact ParSpec.fr_mem.2 (List.mem_of_getElem? hvj))) (by rw [hr'.1]; simpa using h1)]; simp

  have htn : (RN.mk 8 j' vs.length dR.res false kids).toNd = .call j' (dropInp di.params (kids.map RN.toNd)) := by
    rw [← toNdL_dropInp hinp]; rfl
  have henv : findEnv cx.env x = none := by rw [hc.env x, hb]; rfl
  have hself : ∀ sn sps, cx.self = some (sn, sps) → sn ≠ x := by
    intro sn sps hs e; subst e
    rw [hc.selfFresh _ _ hs] at hfd; cases hfd
  refine ⟨.s di.res, ⟨.inl hres, by simp [RN.isInp, RN.tag], by simp [RN.tag]⟩, (by show _ = false; rw [htn]; rfl),
    fun _ => by rw [htn]; have := hc.dlen; simp only [Nd.SP]; omega, fun f hf _ => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  rw [ht, pApp_call henv hself, pCallDef]
  simp only [hfd]
  rw [hpargs _ hm g (by rw [ht] at hf; simp at hf ⊢; omega)]
  simp only [Option.bind_some]
  rw [ite_eq_right hco, htn, ← hkd, ← hmap]
  simp [ParSpec.fr_map, Function.comp_def]

end ParRun
