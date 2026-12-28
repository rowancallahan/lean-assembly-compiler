/- Nano/Parser/ParRunHCall: the call-like heads of a primary (box G, for box B's `HCall`): a call of a FINISHED def and a
prim application reflect ParSpec's `pApp`, given the expression refinement for shorter runs.
`AtomV` / `atomV_run`: an argument-atom segment (leaf, or parenthesised via `prim_paren`) with the spec equation under `VT`. -/
import Nano.Parser.ParRunPrimS
import Nano.Parser.ParRunCallSpec
import Nano.Parser.ParSpecLen
namespace ParRun
open ParSpec

/-- an argument atom: one value pushed; if it is validated, it is `pAtom` (non-tail) at every fuel ≥ 4·|toks| + 1 -/
def AtomV (cx : Cx) (st st' : St) : Prop :=
  ∃ v, Post st st' st.vals v ∧ st'.toks.length < st.toks.length ∧ ShNN v.sh ∧
    (VT (rows st) v → ∃ ty, TyRel v ty ∧
      ∀ f, 4 * st.toks.length + 1 ≤ f → pAtom f cx false st.toks st.nx = some (v.toNd, ty, st'.toks, st'.nx))

theorem atomV_run {n : Nat} (hE : ∀ n' < n, ExprSpec n') {st st' : St} {cx : Cx}
    (h : StarN n ([.argAtom], st) ([], st')) (hc : CxRel st cx) (hnn : CxNN st) : AtomV cx st st' := by
  rcases atom_run h with ⟨r, n', ht, rfl, hrun⟩ | ⟨st1, n', _, hl, hrun⟩
  · obtain ⟨v, st2, n2, _, hpost, hltk, hr2, hsh, hsp⟩ :=
      prim_paren (n := n') (md := 0) (ks := []) (fun k hk => hE k (by omega)) hc hnn ht (by simpa [bm] using hrun)
    obtain ⟨_, he⟩ := hr2.nil_inv
    cases he
    refine ⟨v, hpost, hltk, hsh, fun hvt => ?_⟩
    obtain ⟨ty, hty, _, _, hp⟩ := hsp hvt
    refine ⟨ty, hty, fun f hf => ?_⟩
    have := hp (f + 1) (by omega) (by simp [Gd])
    simp only [tlS_not_one (by omega : (0 : Nat) ≠ 1)] at this
    rw [ht, pApp_paren] at this
    rw [ht]; simpa using this
  · obtain ⟨_, he⟩ := hrun.nil_inv
    cases he
    obtain ⟨r, v, hlt, hk, hp, hst⟩ := hl.eff
    refine ⟨v, ?_, by rw [hst]; exact hlt, ?_, fun _ => ?_⟩
    · rw [hst]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp; omega, Nat.le_refl _, rfl⟩
    · cases hl with
      | num ht => simp [leaf] at hst; obtain ⟨_, rfl, _⟩ := hst; exact ⟨.uw, rfl, rfl⟩
      | nil ht => simp [leaf] at hst; obtain ⟨_, rfl, _⟩ := hst; exact ⟨.ls, rfl, rfl⟩
      | bnew ht => simp [leaf] at hst; obtain ⟨_, rfl, _⟩ := hst; exact ⟨.bf, rfl, rfl⟩
      | loc ht hbd hlo =>
        unfold locOf at hlo; split at hlo
        · cases hlo
        · simp at hlo; subst hlo; simp at hst; obtain ⟨_, rfl, _⟩ := hst
          exact hnn.1 _ (findB_mem hbd)
      | cst ht hbd hd hj hpar hm =>
        obtain ⟨_, rfl⟩ := mkNode_inv hm; simp at hst; obtain ⟨_, rfl, _⟩ := hst
        exact (hnn.2 _ (defs_sub_rows (List.mem_of_getElem? hj))).1
    · obtain ⟨v', ty, r', hst', hty, _, hf⟩ := atomLeaf_spec hc hl false st.nx
      rw [hst] at hst'
      have hv : v' = v := by
        have := congrArg St.vals hst'; simp at this; exact this.symm
      have hr : r' = r := by
        have := congrArg St.toks hst'; simp at this; exact this.symm
      subst hv hr
      refine ⟨ty, hty, fun f hf' => ?_⟩
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [hst]; exact hf g

/-- `tyMatch` from Par1's argument check, with the type facts read off the spec (not `bot`, `len'` is Nat) -/
theorem tyMatch_of2 {p : Ps} {v : RN} {ty : Ty} (hty : TyRel v ty) (hnb : ty ≠ .bot) (hlen : v.tag = 9 → v.a = 1 → ty = .s .nt)
    (hn : p ≠ .sh .nt) (hi : p = .inp ↔ v.isInp = true)
    (hok : v.sh = some (psCode p) ∨ (psCode p = .nt ∧ (v.tag = 1 ∨ (v.tag = 9 ∧ v.a = 1)))) : tyMatch p ty = true := by
  cases ty with
  | bot => exact absurd rfl hnb
  | inp =>
    obtain ⟨hin, _⟩ := hty
    have := hi.mpr hin; subst this; rfl
  | lit =>
    obtain ⟨huw, hni⟩ := hty
    cases p with
    | inp => have := hi.mp rfl; rw [hni] at this; cases this
    | fuel => rfl
    | sh s =>
      rcases hok with h | ⟨h1, _⟩
      · rw [huw] at h; simp [psCode] at h; subst h; rfl
      · exact absurd (by simpa [psCode] using h1) hn
  | s t =>
    obtain ⟨hs, hni, ht1⟩ := hty
    cases p with
    | inp =>
      obtain ⟨l, r, rfl⟩ := hni (hi.mp rfl)
      rcases hok with h | ⟨h1, _⟩ <;> simp_all [psCode]
    | fuel =>
      rcases hok with h | ⟨_, h2 | ⟨h2, h3⟩⟩
      · rw [hs] at h; simp [psCode] at h; subst h; rfl
      · exact absurd h2 ht1
      · have := hlen h2 h3; cases this; rfl
    | sh s =>
      rcases hok with h | ⟨h1, _⟩
      · rw [hs] at h; simp [psCode] at h; subst h; simp [tyMatch]
      · exact absurd (by simpa [psCode] using h1) hn

/-- the two type facts a non-tail atom parse gives -/
theorem atom_facts {f : Nat} {cx : Cx} {ts : List Tok} {nx nx' : Nat} {v : RN} {ty : Ty} {r : List Tok}
    (h : pAtom f cx false ts nx = some (v.toNd, ty, r, nx')) : ty ≠ .bot ∧ (v.tag = 9 → v.a = 1 → ty = .s .nt) := by
  refine ⟨(nobot f).2.2.2 _ _ _ _ h, fun h9 h1 => ?_⟩
  obtain ⟨t, a, b, sh, pe, ks⟩ := v
  simp only [RN.tag, RN.a] at h9 h1
  subst h9 h1
  exact (lenTy f).2.2.2 _ _ _ _ h _ (toNd_prim1 1 b sh pe ks (by decide))

theorem rows_eq {st st' : St} (hd : st'.defs = st.defs) (hc : st'.cur = st.cur) : rows st' = rows st := by
  simp [rows, hd, hc]

/-- `k` argument atoms: the values, and (under validation of all of them) `pArgs` for every matching parameter list -/
theorem argsV {N : Nat} (hE : ∀ n' < N, ExprSpec n') {cx : Cx} : ∀ {k m : Nat} {st st' : St}, Atoms k st st' m → m ≤ N →
    CxRel st cx → CxNN st →
    ∃ vs : List RN, vs.length = k ∧ st'.vals = vs.reverse ++ st.vals ∧ st'.binds = st.binds ∧ st'.defs = st.defs ∧ st'.cur = st.cur ∧
      st'.arm = st.arm ∧ st'.all = st.all ∧ st'.out = st.out ∧ st'.toks.length ≤ st.toks.length ∧ st.nx ≤ st'.nx ∧ (∀ v ∈ vs, ShNN v.sh) ∧
      ((∀ v ∈ vs, VT (rows st) v) → ∃ vts : List (RN × Ty), vts.map (·.1) = vs ∧
        (∀ p ∈ vts, TyRel p.1 p.2 ∧ p.2 ≠ .bot ∧ (p.1.tag = 9 → p.1.a = 1 → p.2 = .s .nt)) ∧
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
    · obtain ⟨ty, hty, hpa⟩ := hsp (hvt v (by simp))
      obtain ⟨vts, hmap, hfacts, hpargs⟩ := hsps (fun u hu => by rw [hrows]; exact hvt u (by simp [hu]))
      have hf0 := atom_facts (hpa _ (Nat.le_refl _))
      refine ⟨(v, ty) :: vts, by simp [hmap], ?_, fun ps hps f hf => ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hty, hf0.1, hf0.2⟩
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
  obtain ⟨vs, hlen, hvals, hb, hd, hcu, harm, hall', hout', htk, hnx, hshs, hsps⟩ :=
    argsV (N := m + n1 + primAr (t - 38) + 1) (fun k hk => hE k (by omega)) hat (by omega)
      (CxRel.transport hc rfl rfl rfl rfl) (CxNN.transport hnn rfl rfl rfl)
  obtain ⟨hall, -, nd, n', hnode, heq, hfin⟩ :=
    call_tail (c := .pr (t - 38)) (as := vs.reverse) (base := st.vals) hvals rfl hk
  have hk0 : ParSpec.fr (place st1 (.pr (t - 38)) - 1) vs.reverse.reverse = vs := by simp only [place, List.reverse_reverse]; exact ParSpec.fr_zero vs
  rw [hk0] at hnode hall
  simp only [List.length_reverse, List.reverse_reverse, callNode, Option.some.injEq] at hnode heq hall
  subst hnode
  refine ⟨RN.mk 9 (t - 38) 0 (some (primRes (t - 38))) false vs,
    { st1 with vals := RN.mk 9 (t - 38) 0 (some (primRes (t - 38))) false vs :: st.vals,
               arena := st1.arena ++ [RN.mk 9 (t - 38) 0 (some (primRes (t - 38))) false vs] },
    n', by omega, ⟨rfl, hb, hd, hcu, harm, hall', by rw [ht]; simp at htk ⊢; omega, hnx, hout'⟩,
    by rw [ht]; simp at htk ⊢; omega, hfin, ⟨_, rfl, primRes_nnt _⟩, fun hvt => ?_⟩
  obtain ⟨vts, hmap, hfacts, hpargs⟩ := hsps hvt.kids
  have hlv : vts.length = vs.length := by rw [← hmap]; simp
  have hinp : InpPair ps vs := prim_inpPair h1 h2 hsig (by omega) hvt.self
  have hm : ArgsMatch ps vts := by
    refine argsMatch_of _ _ (by omega) fun idx i1 i2 => ?_
    have i3 : idx < vs.length := by omega
    obtain ⟨v, w, hv, hw, hcond⟩ := hall (vs.length - 1 - idx) (by omega)
    have e1 := operand_idx vs st.vals idx i3
    simp only [e1] at hv; cases hv
    have e2 : arity st1 (.pr (t - 38)) - (vs.length - 1 - idx + 1) = idx := by
      have : arity st1 (.pr (t - 38)) = primAr (t - 38) := rfl
      rw [this]; omega
    replace hw : parCode st1 (.pr (t - 38)) (arity st1 (.pr (t - 38)) - (vs.length - 1 - idx + 1)) = some w := hw
    rw [e2] at hw
    have hc1 := hcode idx i1
    rw [List.getElem?_eq_getElem i1] at hc1
    simp only [Option.map_some, Option.some.injEq] at hc1
    have e3 : w = psCode ps[idx] := by
      simp only [parCode, Option.some.injEq] at hw; rw [hc1]; exact hw.symm
    subst e3
    have hne : ps[idx] ≠ .sh .nt := fun e => primPar_ne_nt (t - 38) idx (by rw [← hc1, e]; rfl)
    have hvi : (vts[idx]).1 = vs[idx] := by
      have := congrArg (fun l => l[idx]?) hmap
      simpa [List.getElem?_eq_getElem i2, List.getElem?_eq_getElem i3] using this
    obtain ⟨f1, f2, f3⟩ := hfacts _ (List.getElem_mem i2)
    rw [hvi] at f1 f3
    exact tyMatch_of2 f1 f2 f3 hne (by have := hinp.get idx i1 i3; simpa using this) hcond
  have h4 : t - 38 < 4 → ps.head? = some .inp := by
    intro h; have := (hinpi 0).mpr ⟨rfl, h⟩
    cases ps with
    | nil => simp at this
    | cons q qs => simpa using this
  have htn := prim_toNd (p := t - 38) (sh := some (primRes (t - 38))) hinp h4
  refine ⟨.s (primRes (t - 38)), ⟨rfl, by simp [RN.isInp, RN.tag], by simp [RN.tag]⟩, fun hc' => by rw [htn] at hc'; simp [Nd.tailCont] at hc', fun _ => by rw [htn]; trivial, fun f hf _ => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [ht, pApp]
  simp only [hsig]
  rw [hpargs ps hm g (by rw [ht] at hf; simp at hf ⊢; omega)]
  simp only [Option.map_some, List.map_map]
  rw [htn, ← hmap]
  simp [Function.comp_def]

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
    (h : nodeOK ds (RN.mk 8 j b sh pe kids) = true) (hd : ds[j]? = some d) : inpMatch d.params false kids = true := by
  simp only [nodeOK, RN.tag, RN.a, RN.kids, hd] at h
  simp at h
  exact h.2

/-- the counter's argument of a call is a numeral, `len'` or (counter first) any `Nat` -/
theorem cntOk_of {j : Nat} {v : RN} {ty : Ty} {r : List (Nd × Ty)} (hty : TyRel v ty) (hlen : v.tag = 9 → v.a = 1 → ty = .s .nt)
    (h : v.sh = some .nt ∨ v.tag = 1 ∨ (v.tag = 9 ∧ v.a = 1)) (hj : j ≠ 0 → v.tag = 1 ∨ (v.tag = 9 ∧ v.a = 1)) (hnb : ty ≠ .bot) :
    cntOk j ((v.toNd, ty) :: r) = true := by
  have key : v.tag = 1 ∨ (v.tag = 9 ∧ v.a = 1) → cntOk j ((v.toNd, ty) :: r) = true := by
    obtain ⟨t, a, b, sh, pe, ks⟩ := v
    rintro (h | ⟨h, h2⟩)
    · simp only [RN.tag] at h; subst h; rw [RN.toNd_mk]; simp [cntOk]
    · simp only [RN.tag] at h; simp only [RN.a] at h2; subst h h2; rw [toNd_prim1 _ _ _ _ _ (by decide)]; simp [cntOk]
  by_cases hj0 : j = 0
  · rcases h with h | h
    · have : ty = .s .nt := by
        cases ty with
        | s s => rw [hty.1] at h; cases h; rfl
        | lit => rw [hty.1] at h; cases h
        | inp => rw [hty.2] at h; cases h
        | bot => exact absurd rfl hnb
      subst this hj0; unfold cntOk; split <;> simp_all
    · exact key h
  · exact key (hj hj0)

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
  obtain ⟨dR, hrow, hpar, hres, hinv, hnnp, hcnt⟩ := hc.row x _ di hfd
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
    { st1 with vals := RN.mk 8 j' vs.length dR.res false kids :: st.vals, arena := st1.arena ++ [RN.mk 8 j' vs.length dR.res false kids] },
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
    exact tyMatch_of2 f1 f2 f3 (hnnp _ (List.getElem_mem i1)) (by have := hinp.get idx i1 i3; simpa using this) hcond
  have hm : ArgsMatch (ParSpec.mv di.cj di.params) vts := by
    have := hm'.mv (j := di.cj); rw [← hvk, ParSpec.mv_fr] at this; exact this
  have hco : ¬((di.cj ≠ 0 ∨ di.params.head? = some .fuel) ∧ cntOk di.cj (ParSpec.fr di.cj (vts.map (fun p => (p.1.toNd, p.2)))) = false) := by
    rcases hcnt with ⟨_, h0, h1⟩ | ⟨h0, h1⟩
    · rintro ⟨h2 | h2, _⟩
      · exact h2 h0
      · exact h1 h2
    · rintro ⟨_, h2⟩
      rw [ParSpec.fr_map, hvk] at h2
      cases vtk with
      | nil => rw [List.eq_nil_of_length_eq_zero hm'.length] at h1; cases h1
      | cons q qs =>
        obtain ⟨g1, g2, g3⟩ := hfacts' q (by simp)
        have hk0 : kids[0]? = some q.1 := by rw [← hmap']; simp
        have hkpos : 0 < kids.length := by rw [← hmap']; simp
        have hv0 : q.1.sh = some .nt ∨ q.1.tag = 1 ∨ (q.1.tag = 9 ∧ q.1.a = 1) := by
          obtain ⟨v, w, hv, hw, hcond⟩ := hall (vs.length - 1) (by omega)
          have e1 := operand_idx kids st.vals 0 hkpos
          rw [hkl, Nat.sub_zero] at e1
          have : kids[0] = q.1 := by rw [List.getElem?_eq_getElem hkpos] at hk0; simpa using hk0
          simp only [e1, this] at hv; cases hv
          replace hw : parCode st1 (.df j') (arity st1 (.df j') - (vs.length - 1 + 1)) = some w := hw
          have har1 : arity st1 (.df j') = vs.length := by simp [arity, hrows1, hplen, hlen]
          rw [har1, show vs.length - (vs.length - 1 + 1) = 0 by omega] at hw
          have : w = .nt := by
            have h9 : dR.params[0]? = some (psCode .fuel) := by rw [← hpar, List.getElem?_map, ← List.head?_eq_getElem?, h1]; rfl
            simp only [parCode, hrows1, Option.bind_some, h9, Option.some.injEq] at hw
            exact hw.symm
          subst this
          rcases hcond with h | ⟨_, h⟩
          · exact .inl h
          · exact .inr h
        rw [List.map_cons, cntOk_of g1 g3 hv0 (fun hj0 => ?_) g2] at h2
        · cases h2
        · have := hpl (by rw [hplc]; omega)
          rw [hcj] at this
          cases hvj : vs[di.cj]? with
          | none => rw [hvj] at this; cases this
          | some u =>
            rw [hvj] at this
            obtain ⟨r', hr'⟩ := fr_head hvj
            rw [hkd] at hr'; rw [hr'] at hk0; simp at hk0; subst hk0
            simpa [RN.isCnt] using this
  have htn : (RN.mk 8 j' vs.length dR.res false kids).toNd = .call j' (dropInp di.params (kids.map RN.toNd)) := by
    rw [← toNdL_dropInp hinp]; simp [RN.toNd]
  have henv : findEnv cx.env x = none := by rw [hc.env x, hb]; rfl
  have hself : ∀ sn sps, cx.self = some (sn, sps) → sn ≠ x := by
    intro sn sps hs e; subst e
    rw [hc.selfFresh _ _ hs] at hfd; cases hfd
  refine ⟨.s di.res, ⟨hres, by simp [RN.isInp, RN.tag], by simp [RN.tag]⟩, fun hc' => by rw [htn] at hc'; simp [Nd.tailCont] at hc',
    fun _ => by rw [htn]; have := hc.dlen; simp only [Nd.SP]; omega, fun f hf _ => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  rw [ht, pApp_call henv hself, pCallDef]
  simp only [hfd]
  rw [hpargs _ hm g (by rw [ht] at hf; simp at hf ⊢; omega)]
  simp only [Option.bind_some]
  rw [ite_eq_right hco, htn, ← hkd, ← hmap]
  simp [ParSpec.fr_map, Function.comp_def]

end ParRun
