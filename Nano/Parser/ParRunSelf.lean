/- Nano/Parser/ParRunSelf: the self-call (CONTINUE) primary, tasks 46 / 54 (box B) ↔ the self clause of ParSpec `pApp`. -/
import Nano.Parser.ParRunHCall
set_option backward.isDefEq.respectTransparency false
namespace ParRun
open ParSpec

theorem selfArgs_inv {nt st k st'} (h : stepF (.selfArgs nt) st = some (k, st')) :
    let j := st.cur.params.length - 1
    let k0 := st.cur.kd - 1
    (nt = true ∧ k = [.args (.df st.defs.length) k0, .cntArg, .args (.df st.defs.length) (j - k0), .argCheck (.df st.defs.length) j, .mkCall (.df st.defs.length) (j + 1)] ∧
      st' = leaf st 2 0 1 (some .nt)) ∨
    (nt = false ∧ k = [.args (.df st.defs.length) k0, .cntArg, .args (.df st.defs.length) (j - k0), .argCheck (.df st.defs.length) j, .mkCont st.defs.length j] ∧ st' = st) := by
  simp only [stepF] at h
  cases nt
  · simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .inr ⟨rfl, rfl, rfl⟩
  · simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨rfl, rfl, rfl⟩

theorem cntArg_inv {st k st'} (h : stepF .cntArg st = some (k, st')) :
    ∃ fn r bd, st.toks = .id fn :: r ∧ findB st.binds fn = some bd ∧ bd.sh = none ∧ k = [] ∧ st' = { st with toks := r } := by
  simp only [stepF] at h
  split at h
  · split at h
    · split at h
      · cases h; exact ⟨_, _, _, ‹_›, ‹_›, ‹_›, rfl, rfl⟩
      · cases h
    · cases h
  · cases h

/-- the arguments of a self-call as the grammar reads them: the counter is a name at its place, the others are given back in their order -/
def pSelfA (f : Nat) (cx : Cx) (sps : List Ps) (r : List Tok) (nx : Nat) : Option (List (Nd × Ty) × List Tok × Nat) :=
  (pArgs f cx (sps.take cx.sj) r nx).bind fun (as0, r0, nx0) =>
  match r0 with
  | .id fn :: r1 =>
    match findEnv cx.env fn with
    | some (_, .fuel) => (pArgs f cx (sps.drop cx.sj) r1 nx0).map fun (as, r2, nx2) => (as0 ++ as, r2, nx2)
    | _ => none
  | _ => none

/-- **the arguments of a self-call** (44, 56, 44) -/
theorem selfA_run {N n k m : Nat} (hE : ∀ n' < N, ExprSpec n') {cx : Cx} {c c' : Callee} {ks : List Frame} {st fin : St}
    (h : StarN n (.args c k :: .cntArg :: .args c' m :: ks, st) ([], fin)) (hn : n ≤ N) (hc : CxRel st cx) (hnn : CxNN st) (hsj : cx.sj = k) :
    ∃ (vs : List RN) (st3 : St) (n' : Nat), n' < n ∧ StarN n' (ks, st3) ([], fin) ∧ vs.length = k + m ∧ st3.vals = vs.reverse ++ st.vals ∧
      st3.binds = st.binds ∧ st3.defs = st.defs ∧ st3.cur = st.cur ∧ st3.arm = st.arm ∧ st3.all = st.all ∧ st3.out = st.out ∧
      st3.toks.length < st.toks.length ∧ st.nx ≤ st3.nx ∧ (∀ v ∈ vs, ShNN v.sh) ∧
      ((∀ v ∈ vs, VT (rows st) v) → ∃ vts : List (RN × Ty), vts.map (·.1) = vs ∧
        (∀ p ∈ vts, TyRel p.1 p.2 ∧ p.2 ≠ .bot ∧ p.1.pend = false) ∧
        ∀ ps, ArgsMatch ps vts → ∀ f, 4 * st.toks.length + 2 ≤ f →
          pSelfA f cx ps st.toks st.nx = some (vts.map (fun p => (p.1.toNd, p.2)), st3.toks, st3.nx)) := by
  obtain ⟨st1, m1, n1, hat1, hn1, hk1⟩ := args_run _ h
  obtain ⟨as0, hlen1, hvals1, hbb1, hd1, hcu1, harm1, hall1, hout1, htk1, hnx1, hshs1, hsps1⟩ := argsV (N := m1) (fun k hk => hE k (by omega)) hat1 (Nat.le_refl _) hc hnn
  match n1, hk1 with
  | 0, hk1 => exact absurd hk1.zero_nil.1 (by simp)
  | n2 + 1, hk1 =>
  obtain ⟨fr, st2, hs2, hk2⟩ := hk1.head
  obtain ⟨fn, r1, bd, hr, hbd, hnt, rfl, rfl⟩ := cntArg_inv hs2
  obtain ⟨st3, m3, n3, hat3, hn3, hk3⟩ := args_run _ hk2
  have hc1 := CxRel.transport hc hbb1 hd1 hcu1 harm1
  obtain ⟨as1, hlen3, hvals3, hbb3, hd3, hcu3, harm3, hall3, hout3, htk3, hnx3, hshs3, hsps3⟩ :=
    argsV (N := m3) (fun k hk => hE k (by omega)) hat3 (Nat.le_refl _) (CxRel.transport hc1 rfl rfl rfl rfl) (CxNN.transport (CxNN.transport hnn hbb1 hd1 hcu1) rfl rfl rfl)
  have hrows : rows st1 = rows st := rows_eq hd1 hcu1
  have hbi : bd.inp = false := by
    cases hi : bd.inp
    · rfl
    · have := hc1.inp fn bd hbd hi; rw [hnt] at this; cases this
  have hfuel : findEnv cx.env fn = some (bd.slot, .fuel) := by
    rw [hc1.env fn, hbd]; simp [bdPs, hbi, hnt]
  have hl1 : st1.toks.length = r1.length + 1 := by rw [hr]; rfl
  refine ⟨as0 ++ as1, st3, n3, by omega, hk3, by simp [hlen1, hlen3], ?_, hbb3.trans hbb1, hd3.trans hd1, hcu3.trans hcu1, harm3.trans harm1, hall3.trans hall1,
    hout3.trans hout1, ?_, Nat.le_trans hnx1 hnx3, ?_, fun hvt => ?_⟩
  · rw [hvals3]; show as1.reverse ++ st1.vals = _; rw [hvals1]; simp
  · have : st3.toks.length ≤ r1.length := htk3
    omega
  · intro v hv; rcases List.mem_append.mp hv with hv | hv
    · exact hshs1 v hv
    · exact hshs3 v hv
  · obtain ⟨vt0, hm0, hf0, hp0⟩ := hsps1 (fun v hv => hvt v (List.mem_append_left _ hv))
    obtain ⟨vt1, hm1, hf1, hp1⟩ := hsps3 (fun v hv => by show VT (rows st1) v; rw [hrows]; exact hvt v (List.mem_append_right _ hv))
    refine ⟨vt0 ++ vt1, by simp [hm0, hm1], fun p hp => ?_, fun ps hps f hf => ?_⟩
    · rcases List.mem_append.mp hp with hp | hp
      · exact hf0 p hp
      · exact hf1 p hp
    · obtain ⟨a1, a2⟩ := hps.split
      have hl0 : vt0.length = cx.sj := by rw [hsj, ← hlen1, ← hm0]; simp
      rw [hl0] at a1 a2
      have e1 := hp0 _ a1 f hf
      have e2 := hp1 _ a2 f (by show 4 * r1.length + 2 ≤ f; omega)
      simp only at e2
      unfold pSelfA
      rw [e1]
      simp only [Option.bind_some, hr, hfuel, e2, Option.map_some, List.map_append]

theorem rows_last (st : St) : (rows st)[st.defs.length]? = some st.cur := by simp [rows]
theorem rows_getLast (st : St) : (rows st).getLast? = some st.cur := by simp [rows]

/-- a CONT node is validated: its kid is no input; a PAIR kid with no shape passes the input rule on the tail -/
theorem nodeOK_cont {ds : List DefR} {sh : Option Sh} {c : RN} (h : nodeOK ds (RN.mk 11 0 0 sh true [c]) = true) :
    c.isInp = false := by
  cases hc : c.isInp
  · rfl
  · simp [nodeOK, RN.tag, RN.kids, hc] at h

theorem nodeOK_spair {ds : List DefR} {k : Nat} {kids : List RN} (h : nodeOK ds (RN.mk 6 k 0 none false kids) = true) :
    ∃ d, ds.getLast? = some d ∧ d.params.length = kids.length + 1 ∧ inpMatch d.params.tail d.ni kids = true := by
  simp only [nodeOK, RN.tag, RN.kids, RN.sh, RN.a] at h
  revert h
  cases ds.getLast? with
  | none => simp
  | some d => intro h; simp at h; exact ⟨d, rfl, h.1, h.2⟩

/-- fix M: a CONTINUE over one non-tuple state is checked against the last row like a tuple -/
theorem nodeOK_cont1 {ds : List DefR} {sh : Option Sh} {c : RN} (h : nodeOK ds (RN.mk 11 0 0 sh true [c]) = true)
    (hc : c.tag = 6 → c.sh.isSome = true) :
    ∃ d, ds.getLast? = some d ∧ d.params.length = [c].length + 1 ∧ inpMatch d.params.tail d.ni [c] = true := by
  obtain ⟨t, a, b, s, p, ks⟩ := c
  have hc : ¬ (t = 6 ∧ s = none) := fun ⟨h1, h2⟩ => by subst h1 h2; simp [RN.tag, RN.sh] at hc
  cases hd : ds.getLast? with
  | none => simp [nodeOK, RN.tag, RN.kids, RN.sh, hd] at h; exact absurd h.2 hc
  | some d =>
    simp [nodeOK, RN.tag, RN.kids, RN.sh, hd] at h
    have h3 := h.2.resolve_left hc
    exact ⟨d, rfl, by simpa using h3.1, h3.2⟩

theorem dropInp_ne_nil {ps : List Ps} {as : List Nd} (hl : ps.length = as.length) {i : Nat} (hi : i < ps.length)
    (hp : ps[i] ≠ .inp) : dropInp ps as ≠ [] := by
  induction ps generalizing as i with
  | nil => simp at hi
  | cons p ps ih =>
    cases as with
    | nil => simp at hl
    | cons a as =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hp
        cases p <;> simp_all [dropInp]
      | succ i =>
        have := ih (as := as) (by simpa using hl) (by simpa using hi) (by simpa using hp)
        unfold dropInp at this ⊢
        cases p <;> simp_all

/-- the run of `mkCont f j` after the `j` arguments `vs` (source order) were pushed: one CONT node over the kid `c` -/
theorem mkCont_run {f j n : Nat} {ks : List Frame} {st fin : St} {vs base : List RN} {d : DefR}
    (hrow : (rows st)[f]? = some d) (hv : st.vals = vs.reverse ++ base) (hl : vs.length = j) (hj : 1 ≤ j)
    (hno : opNext st.toks = false) (h : StarN n (.mkCont f j :: ks, st) ([], fin)) :
    ∃ c ar n', n' < n ∧ (j = 1 → vs = [c]) ∧ (j ≠ 1 → c = RN.mk 6 j 0 none false vs) ∧
      StarN n' (ks, { st with vals := RN.mk 11 0 0 d.res true [c] :: base, arena := ar }) ([], fin) := by
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | n + 1, h =>
  obtain ⟨k, st1, hs, hrun⟩ := h.head
  simp only [stepF, hrow, hno, Bool.false_eq_true, ite_false] at hs
  by_cases h1 : j = 1
  · subst h1
    obtain ⟨v0, rfl⟩ : ∃ v0, vs = [v0] := by
      match vs, hl with
      | [v0], _ => exact ⟨v0, rfl⟩
    simp only [ite_true, Option.bind_some] at hs
    obtain ⟨st2, hm, he⟩ := Option.map_eq_some_iff.mp hs
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨_, rfl⟩ := mkNode_inv hm
    refine ⟨v0, st.arena ++ [RN.mk 11 0 0 d.res true [v0]], n, by omega, fun _ => rfl, fun h => absurd rfl h, ?_⟩
    simpa [hv] using hrun
  · simp only [h1, ite_false] at hs
    obtain ⟨st2, hm, he⟩ := Option.map_eq_some_iff.mp hs
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨st3, hm1, hm2⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨_, rfl⟩ := mkNode_inv hm1
    obtain ⟨_, rfl⟩ := mkNode_inv hm2
    have e1 : List.take j (vs.reverse ++ base) = vs.reverse := by
      rw [List.take_append_of_le_length (by simp [hl])]; rw [← hl, ← List.length_reverse]; exact List.take_length
    have e2 : List.drop j (vs.reverse ++ base) = base := by
      rw [List.drop_append_of_le_length (by simp [hl])]; simp [← hl]
    refine ⟨RN.mk 6 j 0 none false vs, st.arena ++ [RN.mk 6 j 0 none false vs] ++ [RN.mk 11 0 0 d.res true [RN.mk 6 j 0 none false vs]], n, by omega, fun h => absurd h h1, fun _ => rfl, ?_⟩
    simpa [hv, e1, e2] using hrun

/-- the fuel leaf of a G5 CALL of the def itself -/
def selfLoc : RN := RN.mk 2 0 1 (some .nt) false []

theorem selfLoc_isInp : selfLoc.isInp = false := by decide

/-- the state after the CALL node of a self-call was built over the fuel leaf and the `j` states -/
def selfCallSt (st : St) (f j : Nat) (res : Option Sh) (vs base : List RN) : St :=
  { st with vals := RN.mk 8 f (j + 1) res false (selfLoc :: vs) :: base,
            arena := st.arena ++ [selfLoc, RN.mk 8 f (j + 1) res false (selfLoc :: vs)] }

/-- the G5 CALL branch of `mkCont` (an operator / comma follows): `CALL f (LOCAL 0 1 :: states)`, the fuel leaf allocated last -/
theorem mkCont_call_run {f j n : Nat} {ks : List Frame} {st fin : St} {vs base : List RN} {d : DefR}
    (hrow : (rows st)[f]? = some d) (hv : st.vals = vs.reverse ++ base) (hl : vs.length = j) (hj : 1 ≤ j)
    (hon : opNext st.toks = true) (h : StarN n (.mkCont f j :: ks, st) ([], fin)) :
    (vs.filter RN.isInp).length ≠ j ∧ ∃ n', n' < n ∧ StarN n' (ks, selfCallSt st f j d.res vs base) ([], fin) := by
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | n + 1, h =>
  obtain ⟨k, st1, hs, hrun⟩ := h.head
  have e1 : st.vals.take j = vs.reverse := by rw [hv, ← hl, ← List.length_reverse]; exact List.take_left
  have e2 : st.vals.drop j = base := by rw [hv, ← hl, ← List.length_reverse]; exact List.drop_left
  have hle : j ≤ st.vals.length := by rw [hv]; simp [hl]
  have hz : ¬ (j = 0 ∨ ¬ j ≤ st.vals.length) := by omega
  simp only [stepF, hrow, hon, ite_true, hz, ite_false, e1, e2, List.reverse_reverse] at hs
  by_cases hni : (List.filter RN.isInp vs).length = j
  · simp only [hni, ite_true] at hs; cases hs
  · simp only [hni, ite_false, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨hni, n, by omega, hrun⟩

theorem pApp_self {g : Nat} {cx : Cx} {x : List Nat} {r : List Tok} {nx : Nat} {sps : List Ps}
    (henv : findEnv cx.env x = none) (hs : cx.self = some (x, sps)) :
    pApp (g + 1) cx true (.id x :: r) nx = (pSelfA g cx sps r nx).bind fun (as, r2, nx2) =>
      match dropInp sps (as.map (·.1)) with
      | [] => none
      | cs => some (.cont (mkPairFlat cs), .bot, r2, nx2) := by
  simp only [pApp, pSelfA, henv, hs, beq_self_eq_true, ite_true]
  cases pArgs g cx (sps.take cx.sj) r nx with
  | none => rfl
  | some q =>
    obtain ⟨as0, r0, nx0⟩ := q
    simp only [Option.bind_some]
    match r0 with
    | [] => rfl
    | .k _ :: _ => rfl
    | .num _ :: _ => rfl
    | .id fn :: r1 =>
      cases hf : findEnv cx.env fn with
      | none => simp only [hf]; rfl
      | some q =>
        obtain ⟨sl, p⟩ := q
        cases p <;> simp only [hf] <;> first | rfl | (cases pArgs g cx (sps.drop cx.sj) r1 nx0 <;> rfl)

theorem pApp_self_nt {g : Nat} {cx : Cx} {x : List Nat} {r : List Tok} {nx : Nat} {sps : List Ps}
    (henv : findEnv cx.env x = none) (hs : cx.self = some (x, sps)) :
    pApp (g + 1) cx false (.id x :: r) nx = (pSelfA g cx sps r nx).map fun (as, r2, nx2) =>
      (.call cx.defs.length (.loc 0 1 :: dropInp sps (as.map (·.1))), .s cx.sres, r2, nx2) := by
  simp only [pApp, pSelfA, henv, hs, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]
  cases pArgs g cx (sps.take cx.sj) r nx with
  | none => rfl
  | some q =>
    obtain ⟨as0, r0, nx0⟩ := q
    simp only [Option.bind_some]
    match r0 with
    | [] => rfl
    | .k _ :: _ => rfl
    | .num _ :: _ => rfl
    | .id fn :: r1 =>
      cases hf : findEnv cx.env fn with
      | none => simp only [hf]; rfl
      | some q =>
        obtain ⟨sl, p⟩ := q
        cases p <;> simp only [hf] <;> first | rfl | (cases pArgs g cx (sps.drop cx.sj) r1 nx0 <;> rfl)

theorem toNd_spair {k : Nat} {kids : List RN} (hk : kids.length ≠ 1) : (RN.mk 6 k 0 none false kids).toNd = mkPairFlat (RN.toNdL kids) := by
  rw [RN.toNd_mk]; simp only
  rw [ite_eq_right (by omega)]
  simp only [show ¬((6 : Nat) = 2) by omega, show ¬((6 : Nat) = 3) by omega,
    show ¬((6 : Nat) = 4) by omega, show ¬((6 : Nat) = 5) by omega, ite_true, ite_false, hk]
  cases RN.toNdL kids with
  | nil => rfl
  | cons a l => cases l <;> rfl

theorem toNd_cont {sh : Option Sh} {c : RN} (hc : c.isInp = false) : (RN.mk 11 0 0 sh true [c]).toNd = .cont c.toNd := by
  rw [RN.toNd_mk]; simp [RN.toNdL, hc]

theorem firstLs_01 {ws : List Sh} (h0 : FirstLs ws 0) (h1 : FirstLs ws 1) : False := h1.2 0 (by omega) h0.1



/-- the spec side common to the three self-call shapes (tail CONTINUE, CALL by lookahead, non-tail CALL): the state parameter
list `sps`, the name resolution, and the argument parse once the argument nodes are validated -/
theorem self_core {cx : Cx} {st st2 st3 : St} {x : List Nat} {r1 : List Tok} {vs base : List RN}
    (hc : CxRel st cx) (harm : st.arm = true) (hb : findB st.binds x = none) (hcn : st.cur.name = x)
    (hvals : st3.vals = vs.reverse ++ base) (hlen : vs.length = st.cur.params.length - 1)
    (hd : st3.defs = st.defs) (hcu : st3.cur = st.cur) (hrw2 : rows st2 = rows st) (hr1 : st2.toks = r1) (hnx2 : st2.nx = st.nx)
    (hok : ∀ i, i < st.cur.params.length - 1 → argOK st3 (.df st.defs.length) i)
    (hsps : (∀ v ∈ vs, VT (rows st2) v) → ∃ vts : List (RN × Ty), vts.map (·.1) = vs ∧
        (∀ p ∈ vts, TyRel p.1 p.2 ∧ p.2 ≠ .bot ∧ p.1.pend = false) ∧
        ∀ ps, ArgsMatch ps vts → ∀ f, 4 * st2.toks.length + 2 ≤ f →
          pSelfA f cx ps st2.toks st2.nx = some (vts.map (fun p => (p.1.toNd, p.2)), st3.toks, st3.nx)) :
    ∃ sps, cx.self = some (x, sps) ∧ sps.length = vs.length ∧ sps ≠ [] ∧
      (∀ (i : Nat) (h : i < sps.length), (sps[i] = .inp ↔ (st.cur.ni = false ∧ FirstLs st.cur.params.tail i))) ∧ st.cur.res = some cx.sres ∧
      findEnv cx.env x = none ∧
      ((∀ v ∈ vs, VT (rows st) v) → ∃ vts : List (RN × Ty), vts.map (·.1) = vs ∧
        (∀ p ∈ vts, TyRel p.1 p.2 ∧ p.2 ≠ .bot ∧ p.1.pend = false) ∧ (InpPair sps vs →
          RN.toNdL vs = dropInp sps (vts.map (fun p => p.1.toNd)) ∧
          ∀ g, 4 * r1.length + 2 ≤ g → pSelfA g cx sps r1 st.nx = some (vts.map (fun p => (p.1.toNd, p.2)), st3.toks, st3.nx))) := by
  obtain ⟨sps, hself, hsne, hpar, hinv, hres, -, -⟩ := hc.self harm
  rw [hcn] at hself
  have hspl : sps.length = st.cur.params.length - 1 := by
    have := congrArg List.length hpar; simpa using this
  have hrows3 : (rows st3)[st.defs.length]? = some st.cur := by rw [rows_eq hd hcu]; exact rows_last st
  have hrw3 : rows st3 = rows st := rows_eq hd hcu
  have henv : findEnv cx.env x = none := by rw [hc.env x, hb]; rfl
  refine ⟨sps, hself, by omega, hsne, hinv, hres, henv, fun hvts => ?_⟩
  obtain ⟨vts, hmap, hfacts, hpargs⟩ := hsps (by rw [hrw2]; exact hvts)
  refine ⟨vts, hmap, hfacts, fun hinp => ?_⟩
  have hlv : vts.length = vs.length := by rw [← hmap]; simp
  have hm : ArgsMatch sps vts := by
    refine argsMatch_of _ _ (by omega) fun idx i1 i2 => ?_
    have i3 : idx < vs.length := by omega
    obtain ⟨v, w, hv, hw, hcond⟩ := hok (vs.length - 1 - idx) (by omega)
    have e1 := operand_idx vs base idx i3
    rw [hvals, e1] at hv; cases hv
    have har1 : arity st3 (.df st.defs.length) = st.cur.params.length := by simp [arity, hrw3, rows_last]
    have e2 : arity st3 (.df st.defs.length) - (vs.length - 1 - idx + 1) = idx + 1 := by rw [har1]; omega
    rw [e2] at hw
    have e3 : w = psCode sps[idx] := by
      simp only [parCode, hrw3, rows_last, Option.bind_some] at hw
      have : st.cur.params.tail[idx]? = some (psCode sps[idx]) := by rw [← hpar]; simp [i1]
      rw [List.getElem?_tail] at this
      rw [this] at hw; cases hw; rfl
    subst e3
    have hvi : (vts[idx]).1 = vs[idx] := by
      have := congrArg (fun l => l[idx]?) hmap
      simpa [List.getElem?_eq_getElem i2, List.getElem?_eq_getElem i3] using this
    obtain ⟨f1, f2, f3⟩ := hfacts _ (List.getElem_mem i2)
    rw [hvi] at f1 f3
    exact tyMatch_of2 f1 f2 f3 (by have := hinp.get idx i1 i3; simpa using this) hcond
  refine ⟨?_, fun g hg => ?_⟩
  · rw [toNdL_dropInp hinp, ← hmap]; simp [Function.comp_def]
  · have := hpargs sps hm g (by rw [hr1, hnx2] at *; omega)
    rw [hr1, hnx2] at this; exact this

theorem take_drop_aux (vs : List RN) (a : RN) (t : List RN) :
    ((vs.reverse ++ a :: t).take (vs.length + 1)).reverse = a :: vs ∧ (vs.reverse ++ a :: t).drop (vs.length + 1) = t := by
  have e : vs.reverse ++ a :: t = (vs.reverse ++ [a]) ++ t := by simp
  have l : (vs.reverse ++ [a]).length = vs.length + 1 := by simp
  rw [e, ← l, List.take_left, List.drop_left]
  exact ⟨by simp, rfl⟩

theorem toNdL_ne_nil {vs : List RN} (h : (vs.filter RN.isInp).length ≠ vs.length) : RN.toNdL vs ≠ [] := by
  induction vs with
  | nil => simp at h
  | cons v r ih =>
    rw [RN.toNdL_cons]
    by_cases hv : v.isInp = true
    · rw [ite_eq_left hv]; apply ih
      intro e; apply h; simp [hv, e]
    · rw [ite_eq_right hv]; simp

theorem inpMatch_loc {ps : List Sh} {vs : List RN} {u : Bool} (h : inpMatch ps u (selfLoc :: vs) = true) :
    inpMatch ps.tail u vs = true := by
  cases ps with
  | nil => simp [inpMatch] at h
  | cons w ws =>
    simp only [inpMatch, selfLoc_isInp, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases u with
    | true => simpa using h2
    | false =>
      have hw : (w == .ls) = false := by simpa using h1
      simpa [hw] using h2

/-- **self-call** (`PrimCase.self`: tasks 3 → 46 → 44/47 → 54 / 48): the tail CONTINUE (`md = 1`, no operator after), the G5 CALL
by lookahead (`md = 1`, operator / comma after) and the non-tail CALL (`md ≠ 1`) -/
theorem hcall_self {n : Nat} (hE : ∀ n' < n, ExprSpec n') {md : Nat} {ks : List Frame} {st fin : St} {cx : Cx} {x : List Nat}
    {r : List Tok} (h : StarN n (.prim md :: ks, st) ([], fin)) (hc : CxRel st cx) (hnn : CxNN st)
    (ht : st.toks = .id x :: r) (hb : findB st.binds x = none) (hj : findD (rows st) x = some st.defs.length)
    (harm : st.arm = true) :
    PrimConcl n md ks st fin cx := by
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | n0 + 1, h =>
  obtain ⟨k, st0, hs, hrun⟩ := h.head
  have hstep : stepF (.prim md) st = some ([.selfArgs (!(md == 1))], { st with toks := r }) := by
    have hj' : findD (rows { st with toks := r }) x = some st.defs.length := hj
    simp [stepF, ht, hb, hj']; simp [harm]
  rw [hstep] at hs; cases hs
  match n0, hrun with
  | 0, hrun => exact absurd hrun.zero_nil.1 (by simp)
  | n1 + 1, hrun =>
  obtain ⟨k2, st2, hs2, hrun2⟩ := hrun.head
  have hk := selfArgs_inv hs2
  simp only at hk
  have hcn : st.cur.name = x := by
    rw [findD_rows] at hj; split at hj
    · assumption
    · exact absurd (findD_lt hj) (by omega)
  have hmemR : st.cur ∈ rows st := List.mem_of_getElem? (rows_last st)
  obtain ⟨hj1, hsj, hsjl⟩ : 1 ≤ st.cur.params.length - 1 ∧ cx.sj = st.cur.kd - 1 ∧ st.cur.kd - 1 ≤ st.cur.params.length - 1 := by
    obtain ⟨sps, _, hsne, hpar, _, _, hkd, hsl⟩ := hc.self harm
    have : sps.length ≠ 0 := fun h0 => hsne (List.eq_nil_of_length_eq_zero h0)
    have := congrArg List.length hpar; simp at this; omega
  rcases hk with ⟨hnt', rfl, rfl⟩ | ⟨hnt', rfl, rfl⟩
  · ------------------------------------------------------------ non-tail CALL (md ≠ 1)
    have hmd : md ≠ 1 := by intro e; subst e; simp at hnt'
    obtain ⟨vs, st3, n2, hn1, hk, hlen, hvals, hbb, hd, hcu, harm3, hall', hout', htk, hnx, hshs, hsps⟩ :=
      selfA_run (N := n1) (fun k hk => hE k (by omega)) hrun2 (Nat.le_refl _) (CxRel.transport hc rfl rfl rfl rfl) (CxNN.transport hnn rfl rfl rfl) hsj
    replace hlen : vs.length = st.cur.params.length - 1 := by omega
    replace hd : st3.defs = st.defs := hd
    replace hcu : st3.cur = st.cur := hcu
    obtain ⟨hok, n3, hnq, hk3⟩ := argCheck_run _ hk
    obtain ⟨sps, hself, hspl, hsne, hinv, hres, henv, hcore⟩ :=
      self_core (st3 := st3) (st2 := leaf { st with toks := r } 2 0 1 (some .nt)) (r1 := r) (vs := vs) (base := RN.mk 2 0 1 (some .nt) false [] :: st.vals)
        hc harm hb hcn (by simpa [leaf] using hvals) (by omega) hd hcu rfl rfl rfl (by simpa using hok) (by simpa [rows, leaf] using hsps)
    match n3, hk3 with
    | 0, hk3 => exact absurd hk3.zero_nil.1 (by simp)
    | n4 + 1, hk3 =>
    obtain ⟨k5, st5, hs5, h5⟩ := hk3.head
    obtain ⟨rfl, hc5⟩ := mkCall_inv hs5
    obtain ⟨j', dd, hjj, hrow5, hm5⟩ : ∃ j' dd, (Callee.df st.defs.length) = .df j' ∧ (rows st3)[j']? = some dd ∧
        mkNode st3 8 j' (st.cur.params.length - 1 + 1) dd.res false (st.cur.params.length - 1 + 1) = some st5 := by
      rcases hc5 with ⟨j', dd, hjj, h1, h2⟩ | ⟨p, hp, _⟩ | ⟨p, hp, _⟩ | ⟨hp, _⟩ | ⟨p, hp, _⟩
      · exact ⟨j', dd, hjj, h1, h2⟩
      · cases hp
      · cases hp
      · cases hp
      · cases hp
    cases hjj
    have hrows3 : (rows st3)[st.defs.length]? = some st.cur := by rw [rows_eq hd hcu]; exact rows_last st
    rw [hrow5] at hrows3; cases hrows3
    obtain ⟨hm5', rfl⟩ := mkNode_inv hm5
    have hv5 : (st3.vals.take (st.cur.params.length - 1 + 1)).reverse = selfLoc :: vs := by
      rw [hvals, ← hlen]; exact (take_drop_aux vs selfLoc st.vals).1
    have hv5' : st3.vals.drop (st.cur.params.length - 1 + 1) = st.vals := by
      rw [hvals, ← hlen]; exact (take_drop_aux vs selfLoc st.vals).2
    rw [hv5, hv5'] at h5
    refine ⟨RN.mk 8 st.defs.length (st.cur.params.length - 1 + 1) st.cur.res false (selfLoc :: vs),
      _, n4, by omega, ?post, ?lt, by simpa using h5, (hnn.2 _ hmemR).1, ?spec⟩
    case post =>
      refine ⟨rfl, hbb, hd, hcu, by simpa [leaf] using harm3, by simpa [leaf] using hall', ?_, ?_, by simpa [leaf] using hout'⟩
      · rw [ht]; simp [leaf] at htk ⊢; omega
      · simpa [leaf] using hnx
    case lt => rw [ht]; simp [leaf] at htk ⊢; omega
    case spec =>
      intro hvt
      -- spec side
      have hvts : ∀ v ∈ vs, VT (rows st) v := fun v hv u hu => hvt u (kid_nodes_sub (by simp [hv]) hu)
      have hnode := nodeOK_call hvt.self (rows_last st)
      have hinp : InpPair sps vs := def_inpPair hinv (by omega) (inpMatch_loc hnode)
      obtain ⟨vts, hmap, hfacts, hcore2⟩ := hcore hvts
      obtain ⟨hdn, hpargs⟩ := hcore2 hinp
      have hl0 : selfLoc.toNd = .loc 0 1 := by simp [selfLoc, RN.toNd]
      have htn : (RN.mk 8 st.defs.length (st.cur.params.length - 1 + 1) st.cur.res false (selfLoc :: vs)).toNd =
          .call st.defs.length (.loc 0 1 :: dropInp sps (vts.map (fun p => p.1.toNd))) := by
        rw [← hdn]; simp [RN.toNd, RN.toNdL_cons, selfLoc_isInp, hl0]
      refine ⟨.s cx.sres, ⟨.inl (by simpa [RN.sh] using hres), by simp [RN.isInp, RN.tag], by simp [RN.tag]⟩,
        (by show _ = false; rw [htn]; rfl), fun hm => absurd hm hmd, fun f hf' _ => ?_⟩
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [tlS_not_one hmd, ht, pApp_self_nt henv hself, hpargs g (by rw [ht] at hf'; simp at hf' ⊢; omega)]
      simp only [Option.map_some, List.map_map]
      rw [htn, hc.dlen]
      simp [Function.comp_def]
  · ------------------------------------------------------------ tail (md = 1): CONTINUE, or CALL by lookahead
    have hmd1 : md = 1 := by simpa using hnt'
    subst hmd1
    obtain ⟨vs, st3, n2, hn1, hk, hlen, hvals, hbb, hd, hcu, harm3, hall', hout', htk, hnx, hshs, hsps⟩ :=
      selfA_run (N := n1) (fun k hk => hE k (by omega)) hrun2 (Nat.le_refl _) (CxRel.transport hc rfl rfl rfl rfl) (CxNN.transport hnn rfl rfl rfl) hsj
    replace hlen : vs.length = st.cur.params.length - 1 := by omega
    replace hd : st3.defs = st.defs := hd
    replace hcu : st3.cur = st.cur := hcu
    obtain ⟨hok, n3, hnq, hk3⟩ := argCheck_run _ hk
    obtain ⟨sps, hself, hspl, hsne, hinv, hres, henv, hcore⟩ :=
      self_core (st3 := st3) (st2 := { st with toks := r }) (r1 := r) (vs := vs) (base := st.vals)
        hc harm hb hcn hvals (by omega) hd hcu rfl rfl rfl hok hsps
    have hrows3 : (rows st3)[st.defs.length]? = some st.cur := by rw [rows_eq hd hcu]; exact rows_last st
    have hj1' : 1 ≤ st.cur.params.length - 1 := hj1
    by_cases hon : opNext st3.toks = true
    · -- CALL by lookahead
      obtain ⟨hni, n4, hn4, hfin⟩ := mkCont_call_run hrows3 hvals (by omega) hj1' hon hk3
      refine ⟨RN.mk 8 st.defs.length (st.cur.params.length - 1 + 1) st.cur.res false (selfLoc :: vs),
        selfCallSt st3 st.defs.length (st.cur.params.length - 1) st.cur.res vs st.vals, n4, by omega,
        ⟨rfl, hbb, hd, hcu, by simpa [selfCallSt] using harm3, by simpa [selfCallSt] using hall', ?_, ?_, by simpa [selfCallSt] using hout'⟩,
        ?_, hfin, (hnn.2 _ hmemR).1, fun hvt => ?_⟩
      · rw [ht]; simp [selfCallSt] at htk ⊢; omega
      · simpa [selfCallSt] using hnx
      · rw [ht]; simp [selfCallSt] at htk ⊢; omega
      · have hvts : ∀ v ∈ vs, VT (rows st) v := fun v hv u hu => hvt u (kid_nodes_sub (by simp [hv]) hu)
        have hnode := nodeOK_call hvt.self (rows_last st)
        have hinp : InpPair sps vs := def_inpPair hinv (by omega) (inpMatch_loc hnode)
        obtain ⟨vts, hmap, hfacts, hcore2⟩ := hcore hvts
        obtain ⟨hdn, hpargs⟩ := hcore2 hinp
        have hl0 : selfLoc.toNd = .loc 0 1 := by simp [selfLoc, RN.toNd]
        have htn : (RN.mk 8 st.defs.length (st.cur.params.length - 1 + 1) st.cur.res false (selfLoc :: vs)).toNd =
            .call st.defs.length (.loc 0 1 :: dropInp sps (vts.map (fun p => p.1.toNd))) := by
          rw [← hdn]; simp [RN.toNd, RN.toNdL_cons, selfLoc_isInp, hl0]
        have hne : RN.toNdL vs ≠ [] := toNdL_ne_nil (by omega)
        refine ⟨.s cx.sres, ⟨.inl (by simpa [RN.sh] using hres), by simp [RN.isInp, RN.tag], by simp [RN.tag]⟩,
          (by show _ = false; rw [htn]; rfl), fun _ => ?_, fun f hf' _ => ?_⟩
        · rw [htn]; simp only [Nd.SP]
          rintro ⟨_, hl⟩
          rw [hdn] at hne
          cases hh : dropInp sps (vts.map (fun p => p.1.toNd)) with
          | nil => rw [hh] at hne; exact hne rfl
          | cons a l => rw [hh] at hl; simp at hl
        · obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
          have e1 : tlS 1 (selfCallSt st3 st.defs.length (st.cur.params.length - 1) st.cur.res vs st.vals).toks = false := by
            simp [tlS, selfCallSt, hon]
          rw [e1, ht, pApp_self_nt henv hself, hpargs g (by rw [ht] at hf'; simp at hf' ⊢; omega)]
          simp only [Option.map_some, List.map_map]
          rw [htn, hc.dlen]
          simp [Function.comp_def, selfCallSt]
    · -- tail CONTINUE
      have hno : opNext st3.toks = false := by simpa using hon
      obtain ⟨c, ar, n4, hn4, hc1, hc2, hfin⟩ := mkCont_run hrows3 hvals (by omega) hj1' hno hk3
      refine ⟨RN.mk 11 0 0 st.cur.res true [c], { st3 with vals := RN.mk 11 0 0 st.cur.res true [c] :: st.vals, arena := ar },
        n4, by omega, ⟨rfl, hbb, hd, hcu, by simpa using harm3, by simpa using hall', ?_, by simpa using hnx, by simpa using hout'⟩,
        ?_, hfin, (hnn.2 _ hmemR).1, fun hvt => ?_⟩
      · rw [ht]; simp at htk ⊢; omega
      · rw [ht]; simp at htk ⊢; omega
      have hci : c.isInp = false := nodeOK_cont hvt.self
      have hvc : VT (rows st) c := hvt.kid (by simp)
      have hvts : ∀ v ∈ vs, VT (rows st) v := by
        by_cases h1 : st.cur.params.length - 1 = 1
        · rw [hc1 (by omega)]; intro v hv; simp at hv; subst hv; exact hvc
        · rw [hc2 (by omega)] at hvc; intro v hv; exact hvc.kid hv
      have hlsp : vs.length = sps.length := by omega
      obtain ⟨vts, hmap, hfacts, hcore2⟩ := hcore hvts
      have hinp : InpPair sps vs := by
        by_cases h1 : st.cur.params.length - 1 = 1
        · have e := hc1 (by omega)
          have hcs : c.tag = 6 → c.sh.isSome = true := by
            obtain ⟨⟨c', ty⟩, hcm, rfl⟩ : ∃ q ∈ vts, q.1 = c := by
              have : c ∈ vts.map (·.1) := by rw [hmap, e]; simp
              simpa using this
            obtain ⟨f1, f2, f3⟩ := hfacts _ hcm
            cases ty with
            | s s => rw [f1.shE f2 f3]; exact fun _ => rfl
            | lit => exact fun h => absurd h f1.2.1
            | inp => simp [f1.2]
            | bot => exact absurd rfl f2
          obtain ⟨d, hd1, _, hm⟩ := nodeOK_cont1 hvt.self hcs
          rw [rows_getLast] at hd1; cases hd1
          rw [e]; rw [e] at hlsp
          exact def_inpPair hinv hlsp hm
        · rw [hc2 (by omega)] at hvc
          obtain ⟨d, hd1, _, hm⟩ := nodeOK_spair hvc.self
          rw [rows_getLast] at hd1; cases hd1
          exact def_inpPair hinv hlsp hm
      obtain ⟨hdn, hpargs⟩ := hcore2 hinp
      have hne : RN.toNdL vs ≠ [] := by
        rw [toNdL_dropInp hinp]
        by_cases h1 : st.cur.params.length - 1 = 1
        · refine dropInp_ne_nil (by simp; omega) (i := 0) (by omega) fun e => ?_
          have e' := hc1 (by omega); subst e'
          have := (hinp.get 0 (by omega) (by simp)).mp e
          simp [hci] at this
        · by_cases e0 : sps[0]'(by omega) = .inp
          · refine dropInp_ne_nil (by simp; omega) (i := 1) (by omega) fun e1 => ?_
            exact firstLs_01 ((hinv 0 (by omega)).mp e0).2 ((hinv 1 (by omega)).mp e1).2
          · exact dropInp_ne_nil (by simp; omega) (i := 0) (by omega) e0
      have htn : (RN.mk 11 0 0 st.cur.res true [c]).toNd = .cont (mkPairFlat (RN.toNdL vs)) := by
        rw [toNd_cont hci]
        by_cases h1 : st.cur.params.length - 1 = 1
        · have e := hc1 (by omega); subst e; simp [RN.toNdL, hci, mkPairFlat]
        · rw [hc2 (by omega), toNd_spair (by omega)]
      refine ⟨.bot, rfl, (by show _ = true; rw [htn]; rfl), fun _ => by rw [htn]; trivial, fun f hf' _ => ?_⟩
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have e1 : tlS 1 ({ st3 with vals := RN.mk 11 0 0 st.cur.res true [c] :: st.vals, arena := ar } : St).toks = true := by
        simp [tlS, hno]
      rw [e1, ht, pApp_self henv hself, hpargs g (by rw [ht] at hf'; simp at hf' ⊢; omega)]
      simp only [Option.bind_some, List.map_map]
      have hd2 : dropInp sps (List.map ((fun x => x.fst) ∘ fun p => (p.1.toNd, p.2)) vts) = RN.toNdL vs := by
        rw [hdn]; simp [Function.comp_def]
      rw [hd2, htn]
      revert hne
      cases RN.toNdL vs with
      | nil => intro h; exact absurd rfl h
      | cons a l => intro _; rfl

/-- `HCall` (B's hypothesis in `all_specs`): def call (G), prim application (G), self-call (B) -/
theorem hcall_all (n : Nat) (hE : ∀ n' < n, ExprSpec n') : HCall n := by
  intro md ks st fin cx h hc hnn hh
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | n0 + 1, h =>
  obtain ⟨k, st0, hs, hrun⟩ := h.head
  cases prim_inv hs with
  | ifs _ ht => rcases hh with ⟨x, r, ht', _⟩ | ⟨t, r, ht', h1, h2⟩ | ⟨t, r, ht', h1, h2⟩ <;> rw [ht] at ht' <;> simp at ht' <;> omega
  | lets _ ht => rcases hh with ⟨x, r, ht', _⟩ | ⟨t, r, ht', h1, h2⟩ | ⟨t, r, ht', h1, h2⟩ <;> rw [ht] at ht' <;> simp at ht' <;> omega
  | leaf _ hbd =>
    rcases hh with ⟨x, r, ht, hb⟩ | ⟨t, r, ht, h1, h2⟩ | ⟨t, r, ht, h1, h2⟩
    · have := hbd x r ht; rw [hb] at this; cases this
    · exact prim_leaf hc hnn ‹_› hbd (by simpa using hrun)
    · exact prim_leaf hc hnn ‹_› hbd (by simpa using hrun)
  | paren ht => rcases hh with ⟨x, r, ht', _⟩ | ⟨t, r, ht', h1, h2⟩ | ⟨t, r, ht', h1, h2⟩ <;> rw [ht] at ht' <;> simp at ht' <;> omega
  | self ht hb hj harm => exact hcall_self hE h hc hnn ht hb hj harm
  | call ht hb hj hne => exact hcall_def hE h hc hnn ht hb hj hne
  | primTok ht h1 h2 => exact hcall_prim hE h hc hnn ht h1 h2
  | @mark t r ht h1 =>
    by_cases c : t = 134
    · subst c; exact hcall_pte hE h hc hnn ht
    · exact hcall_mark hE h hc hnn ht (by omega)

/-- **the expression refinement** (Layer 2 → ParSpec), for every run length -/
theorem expr_specs : ∀ n, BinSpec n ∧ LoopSpec n ∧ PrimSpec n ∧ ExprSpec n := all_specs hcall_all

end ParRun
