/- Nano/Parser/ParRunLoop: Layer-2 FUEL-LOOP defs ↔ ParSpec `pDef`'s loop branch (box B).
`arrows_spec`: the state types (`tyAtom`/`stateTy` loop, 61/74) are `pArrows`; the def row grows by `stAdd` per state. -/
import Nano.Parser.ParRunHdr
import Nano.Parser.ParRunSelf
import Nano.Parser.ParRunDefs
set_option backward.isDefEq.respectTransparency false
namespace ParRun
open ParSpec

/-- stateTy (74): one more state parameter of code `w` -/
def stAdd (c : DefR) (w : Sh) : DefR :=
  let n1 := w == .ls && !hasLs (c.params.map some)
  { c with npw := if n1 then c.npw else c.npw + w.width, params := c.params ++ [w], nni := if n1 then c.nni else c.nni + 1 }

theorem pArrows_succ (f : Nat) (ts : List Tok) : pArrows (f + 1) ts = (pTy f ts).bind fun (t, r) =>
    match r with
    | .k 17 :: r1 => (pArrows f r1).map fun (l, r2) => (t :: l, r2)
    | _ => some ([t], r) := by
  rw [pArrows]; rfl

/-- `ExprSpec` plus the run prefix as a `Star` (an expression frame is self-contained) -/
theorem expr_star {n md : Nat} {ks : List Frame} {st fin : St} {cx : Cx} (hmd : md < 2)
    (h : StarN n (.expr 0 md :: ks, st) ([], fin)) (hc : CxRel st cx) (hnn : CxNN st) :
    ∃ v st' n', n' < n ∧ Post st st' st.vals v ∧ st'.toks.length < st.toks.length ∧ StarN n' (ks, st') ([], fin) ∧
      Stop 0 st'.toks ∧ ShNN v.sh ∧
      (VT (rows st) v → ∃ ty, TyRel v ty ∧ PT v ∧ (md = 1 → v.toNd.SP cx.defs.length) ∧
        ∀ f, 4 * st.toks.length + 4 ≤ f → Gd md v st'.toks → pExpr f cx (tlS md st'.toks) st.toks st.nx = some (v.toNd, ty, st'.toks, st'.nx)) ∧
      Star (.expr 0 md :: ks, st) (ks, st') := by
  obtain ⟨X, n1, n2, hn, e1, e2⟩ := StarN.split (k := [.expr 0 md]) (ks := ks) h
  obtain ⟨v, st', n', hn', hP, hlt, h3, hS, hNN, hV⟩ := (expr_specs n1).2.2.2 md [] _ X cx hmd e1 hc hnn
  obtain ⟨rfl, he⟩ := StarN.nil_inv h3
  have eX : st' = X := by have := congrArg Prod.snd he; simpa using this.symm
  subst eX
  exact ⟨v, st', n2, by omega, hP, hlt, e2, hS, hNN, hV, by simpa using Star.append ks e1.toStar⟩

/-- after a type: `→` and more types, or the end -/
def tailK (f : Nat) (t : TyR) : List Tok → Option (List TyR × List Tok)
  | .k 17 :: r1 => (pArrows f r1).map fun (l, r2) => (t :: l, r2)
  | r => some ([t], r)

theorem pArrows_tail (f : Nat) (ts : List Tok) : pArrows (f + 1) ts = (pTy f ts).bind fun (t, r) => tailK f t r := by
  rw [pArrows_succ]
  cases pTy f ts with
  | none => rfl
  | some q =>
    obtain ⟨t, r⟩ := q
    simp only [Option.bind_some]
    unfold tailK
    split <;> rfl

/-- one state type of the header: the counter's type gives its place, any other one a parameter -/
def stF (c : DefR) (w : Sh) : DefR := if w = .nt then { c with kd := c.params.length } else stAdd c w

theorem trRes_nt {t : TyR} (h : trRes t = .nt) : t = .sh .nt := by
  cases t with
  | lst => simp [trRes] at h
  | sh w => simp [trRes] at h; rw [h]

/-- exactly one `Nat` -/
def OneNt (k : Nat) (ts : List TyR) : Prop :=
  (k ≠ 0 ∧ ∀ u ∈ ts, trRes u ≠ .nt) ∨ (k = 0 ∧ ∃ a b, ts = a ++ .sh .nt :: b ∧ ∀ u ∈ a ++ b, trRes u ≠ .nt)

/-- **the header's types** (74 / 61), from the task after a type -/
theorem states_spec : ∀ n {ks : List Frame} {st fin : St} {t : TyR}, StarN n (.stateTy :: ks, st) ([], fin) → st.ty = some (trRes t) →
    (trRes t).nnt = true → 1 ≤ st.cur.params.length →
    ∃ (ts : List TyR) (res : TyR) (r : List Tok) (n' : Nat), n' < n ∧ r.length ≤ st.toks.length ∧
      (∀ f, 2 * st.toks.length + 3 ≤ f → tailK f t st.toks = some (ts ++ [res], r)) ∧
      (∀ u ∈ ts, (trRes u).nnt = true) ∧ (trRes res).nnt = true ∧ OneNt st.cur.kd ts ∧ ((ts.map trRes).foldl stF st.cur).params.length ≠ 1 ∧
      StarN n' (.armsStart :: ks, { st with toks := r, ty := some (trRes res), cur := (ts.map trRes).foldl stF st.cur }) ([], fin) ∧
      Star (.stateTy :: ks, st) (.armsStart :: ks, { st with toks := r, ty := some (trRes res), cur := (ts.map trRes).foldl stF st.cur }) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro ks st fin t h hty hnnt hpl
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | m + 1, h =>
  obtain ⟨k, st2, hs, h2⟩ := h.head
  have hs0 := hs
  -- one more type
  have more : ∀ r1, st.toks = .k 17 :: r1 → k = [.tyAtom, .stateTy] → st2 = { st with toks := r1, cur := stF st.cur (trRes t) } →
      (∀ ts, OneNt (stF st.cur (trRes t)).kd ts → OneNt st.cur.kd (t :: ts)) → 1 ≤ (stF st.cur (trRes t)).params.length →
      ∃ (ts : List TyR) (res : TyR) (r : List Tok) (n' : Nat), n' < m + 1 ∧ r.length ≤ st.toks.length ∧
      (∀ f, 2 * st.toks.length + 3 ≤ f → tailK f t st.toks = some (ts ++ [res], r)) ∧
      (∀ u ∈ ts, (trRes u).nnt = true) ∧ (trRes res).nnt = true ∧ OneNt st.cur.kd ts ∧ ((ts.map trRes).foldl stF st.cur).params.length ≠ 1 ∧
      StarN n' (.armsStart :: ks, { st with toks := r, ty := some (trRes res), cur := (ts.map trRes).foldl stF st.cur }) ([], fin) ∧
      Star (.stateTy :: ks, st) (.armsStart :: ks, { st with toks := r, ty := some (trRes res), cur := (ts.map trRes).foldl stF st.cur }) := by
    intro r1 htk hk hst hone hpl2
    subst hk hst
    obtain ⟨t2, r2, n1, hn1, hlt, hpTy, hT, h1, hnn2⟩ := ty_star h2
    obtain ⟨ts, res, r, n', hn', hrl, htl, hts, hres, ho, hp1, h3, hT3⟩ := ih n1 (by omega) h1 rfl hnn2 hpl2
    simp only [St.withTy] at hrl htl ho hp1 h3 hT3 hpTy hlt
    refine ⟨t :: ts, res, r, n', by omega, by rw [htk]; simp; omega, fun f hf => ?_, ?_, hres, hone ts ho, hp1, h3, ?_⟩
    · obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [htk] at hf ⊢
      simp only [List.length_cons] at hf
      show (pArrows (g + 1) r1).map (fun (l, r2) => (t :: l, r2)) = _
      rw [pArrows_tail, hpTy g (by omega)]
      simp only [Option.bind_some]
      rw [htl g (by omega)]; rfl
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hnnt
      · exact hts u hu
    · exact ((Star.one (fs := ks) hs0).trans hT).trans hT3
  change stateF st = some (k, st2) at hs
  unfold stateF at hs
  rw [hty] at hs
  dsimp only at hs
  split at hs
  · rename_i r1 htk
    split at hs
    · rename_i hw
      split at hs
      · rename_i hc
        cases hs
        exact more r1 htk rfl (by simp only [stF, hw, ite_true, hty]) (fun ts ho => by
          have ht := trRes_nt hw; subst ht
          rcases ho with ⟨_, ho⟩ | ⟨h0, _⟩
          · exact .inr ⟨hc.1, [], ts, rfl, ho⟩
          · simp only [stF, trRes, ite_true] at h0; omega) (by simp only [stF, hw, ite_true]; exact hpl)
      · cases hs
    · rename_i hw
      by_cases hcap : 2 ^ 20 ≤ (if (trRes t == Sh.ls && !hasLs (List.map some st.cur.params)) = true then st.cur.npw else st.cur.npw + (trRes t).width)
      · rw [ite_eq_left hcap] at hs; cases hs
      rw [ite_eq_right hcap] at hs
      cases hs
      exact more r1 htk rfl (by simp only [stF, hw, ite_false, hty]; rfl) (fun ts ho => by
        have hk : (stF st.cur (trRes t)).kd = st.cur.kd := by simp only [stF, hw, ite_false]; rfl
        rw [hk] at ho
        rcases ho with ⟨h0, ho⟩ | ⟨h0, a, b, rfl, ho⟩
        · exact .inl ⟨h0, fun u hu => by rcases List.mem_cons.mp hu with rfl | hu; exact hw; exact ho u hu⟩
        · exact .inr ⟨h0, t :: a, b, rfl, fun u hu => by rcases List.mem_cons.mp hu with rfl | hu; exact hw; exact ho u hu⟩)
        (by simp only [stF, hw, ite_false, stAdd, List.length_append]; omega)
  · rename_i hnot
    split at hs
    · cases hs
    rename_i hk0
    split at hs
    · cases hs
    rename_i hp1
    cases hs
    have e : ({ st with toks := st.toks, ty := some (trRes t) } : St) = st := by rw [← hty]
    refine ⟨[], t, st.toks, m, by omega, Nat.le_refl _, fun f hf => ?_, by simp, hnnt, .inl ⟨hk0, by simp⟩, hp1, ?_, ?_⟩
    · unfold tailK; split
      · rename_i r1 e1; exact absurd e1 (hnot r1)
      · rfl
    · simp only [List.map_nil, List.foldl_nil, e]; exact h2
    · simp only [List.map_nil, List.foldl_nil, e]; exact Star.one (fs := ks) hs0

theorem fold_stF_no : ∀ (l : List TyR), (∀ u ∈ l, trRes u ≠ .nt) → ∀ c : DefR, (l.map trRes).foldl stF c = (l.map trRes).foldl stAdd c
  | [], _, _ => rfl
  | u :: l, h, c => by
    simp only [List.map_cons, List.foldl_cons]
    rw [fold_stF_no l (fun x hx => h x (by simp [hx]))]
    simp only [stF, h u (by simp), ite_false]

theorem fold_kd (k : Nat) : ∀ (l : List Sh) (c : DefR), l.foldl stAdd { c with kd := k } = { l.foldl stAdd c with kd := k }
  | [], _ => rfl
  | w :: l, c => by simp only [List.foldl_cons]; exact fold_kd k l (stAdd c w)

theorem fold_len : ∀ (l : List Sh) (c : DefR), (l.foldl stAdd c).params.length = c.params.length + l.length
  | [], _ => rfl
  | w :: l, c => by simp only [List.foldl_cons, fold_len l]; simp [stAdd]; omega

/-- the row of a header with its `Nat` after the types `a` -/
theorem fold_one {a b : List TyR} (h : ∀ u ∈ a ++ b, trRes u ≠ .nt) (c : DefR) :
    ((a ++ .sh .nt :: b).map trRes).foldl stF c = { ((a ++ b).map trRes).foldl stAdd c with kd := c.params.length + a.length } := by
  simp only [List.map_append, List.map_cons, List.foldl_append, List.foldl_cons]
  rw [fold_stF_no a (fun u hu => h u (by simp [hu])), fold_stF_no b (fun u hu => h u (by simp [hu]))]
  rw [show stF ((a.map trRes).foldl stAdd c) (trRes (.sh .nt)) = { (a.map trRes).foldl stAdd c with kd := ((a.map trRes).foldl stAdd c).params.length } from rfl,
    fold_kd, fold_len]
  simp

theorem hasLs_snoc (ps : List Sh) (w : Sh) : hasLs ((ps ++ [w]).map some) = (hasLs (ps.map some) || w == .ls) := by
  simp only [hasLs, List.map_append, List.any_append, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
  cases w <;> simp

/-- the row after the state types: parameters / width are `stateKinds`' -/
theorem fold_stAdd : ∀ (ts : List TyR), (∀ t ∈ ts, t ≠ .sh .ls) → ∀ c : DefR,
    ((ts.map trRes).foldl stAdd c).params = c.params ++ (stateKinds (hasLs (c.params.map some)) ts).map psCode ∧
    ((ts.map trRes).foldl stAdd c).npw = c.npw + ((stateKinds (hasLs (c.params.map some)) ts).map Ps.width).sum ∧
    ((ts.map trRes).foldl stAdd c).name = c.name ∧ ((ts.map trRes).foldl stAdd c).res = c.res ∧
    ((ts.map trRes).foldl stAdd c).kd = c.kd
  | [], _, c => by simp [stateKinds]
  | t :: ts, hl, c => by
    have ht : t ≠ .sh .ls := hl t (by simp)
    obtain ⟨h1, h2, h3, h4, h5⟩ := fold_stAdd ts (fun u hu => hl u (by simp [hu])) (stAdd c (trRes t))
    simp only [List.map_cons, List.foldl_cons]
    have hu : hasLs ((stAdd c (trRes t)).params.map some) = (pickPs (hasLs (c.params.map some)) true t).2 := by
      simp only [stAdd, hasLs_snoc]
      cases t with
      | sh s => cases s <;> simp_all [pickPs, trRes]
      | lst => cases hh : hasLs (c.params.map some) <;> simp [pickPs, trRes]
    rw [hu] at h1 h2
    refine ⟨?_, ?_, by rw [h3]; rfl, by rw [h4]; rfl, by rw [h5]; rfl⟩
    · rw [h1]; simp only [stAdd, stateKinds, List.map_cons, List.append_assoc, List.singleton_append]
      congr 2
      cases t with
      | sh s => rfl
      | lst => cases hasLs (c.params.map some) <;> rfl
    · rw [h2]; simp only [stAdd, stateKinds, List.map_cons, List.sum_cons]
      cases t with
      | sh s =>
        have : s ≠ .ls := fun e => ht (by rw [e])
        simp [pickPs, trRes, this, Ps.width]; omega
      | lst => cases hh : hasLs (c.params.map some) <;> simp [pickPs, trRes, Ps.width, Sh.width] <;> omega

theorem stateKinds_length : ∀ (u : Bool) (ts : List TyR), (stateKinds u ts).length = ts.length
  | _, [] => rfl
  | u, t :: ts => by simp [stateKinds, stateKinds_length _ ts]

theorem firstLs_cons_zero (w : Sh) (ws : List Sh) : FirstLs (w :: ws) 0 ↔ w = .ls := by
  simp [FirstLs]

theorem firstLs_cons_succ (w : Sh) (ws : List Sh) (i : Nat) : FirstLs (w :: ws) (i + 1) ↔ w ≠ .ls ∧ FirstLs ws i := by
  unfold FirstLs
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => h2 0 (by omega) (by simp [e]), by simpa using h1, fun j hj => ?_⟩
    have := h2 (j + 1) (by omega); simpa using this
  · rintro ⟨hw, h1, h2⟩
    refine ⟨by simpa using h1, fun j hj => ?_⟩
    cases j with
    | zero => simp [hw]
    | succ j => simpa using h2 j (by omega)

/-- the input state is the first List state (and none if a List came before) -/
theorem stateKinds_inp : ∀ (ts : List TyR), (∀ t ∈ ts, t ≠ .sh .ls) → ∀ (u : Bool) (i : Nat) (h : i < (stateKinds u ts).length),
    ((stateKinds u ts)[i] = .inp ↔ (u = false ∧ FirstLs (ts.map trRes) i))
  | [], _, _, i, h => by simp [stateKinds] at h
  | t :: ts, hl, u, i, h => by
    have ht : t ≠ .sh .ls := hl t (by simp)
    cases i with
    | zero =>
      simp only [stateKinds, List.getElem_cons_zero, List.map_cons, firstLs_cons_zero]
      cases t with
      | sh s =>
        have : s ≠ .ls := fun e => ht (by rw [e])
        simp [pickPs, trRes, this]
      | lst => cases u <;> simp [pickPs, trRes]
    | succ i =>
      simp only [stateKinds, List.getElem_cons_succ, List.map_cons, firstLs_cons_succ]
      rw [stateKinds_inp ts (fun v hv => hl v (by simp [hv])) _ i (by simpa [stateKinds] using h)]
      cases t with
      | sh s =>
        have : s ≠ .ls := fun e => ht (by rw [e])
        simp [pickPs, trRes, this]
      | lst => cases u <;> simp [pickPs, trRes]

/-- the binding armBind (76) makes for parameter `b` -/
def armBd (st : St) (b : Nat) (x : List Nat) (w : Sh) : Bd :=
  ⟨x, st.sslot, some w, w == .ls && !(hasLs ((st.cur.params.take b).map some))⟩

theorem nextA_inv {stp : Bool} {b : Nat} {t : Tok} {st st' : St} {k : List Frame} (h : nextA stp b t st = some (k, st')) :
    st' = st ∧ ((b < st.cur.params.length ∧ t = .k 15 ∧ k = [.armBind stp b]) ∨ (¬ b < st.cur.params.length ∧ t = .k 19 ∧ k = armK stp)) := by
  unfold nextA at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, .inl ⟨‹_›, ‹_›, rfl⟩⟩
    · cases h
  · split at h
    · cases h; exact ⟨rfl, .inr ⟨‹_›, ‹_›, rfl⟩⟩
    · cases h

theorem armBind_inv {stp : Bool} {b : Nat} {st : St} {k : List Frame} {st' : St} (h : stepF (.armBind stp b) st = some (k, st')) :
    ∃ w x t r, st.cur.params[b]? = some w ∧ st.toks = .id x :: t :: r ∧ findB st.binds x = none ∧
      ((b + 1 = st.cur.kd ∧ t = .k 15 ∧ k = [.armCnt stp (b + 1)]) ∨
       (b + 1 ≠ st.cur.kd ∧ b + 1 < st.cur.params.length ∧ t = .k 15 ∧ k = [.armBind stp (b + 1)]) ∨
       (b + 1 ≠ st.cur.kd ∧ ¬ b + 1 < st.cur.params.length ∧ t = .k 19 ∧ k = armK stp)) ∧
      st' = { st with toks := r, binds := st.binds ++ [armBd st b x w],
                      sslot := if (armBd st b x w).inp then st.sslot else st.sslot + w.width } := by
  simp only [stepF] at h
  split at h
  case h_2 => cases h
  rename_i w x t r hw ht
  split at h
  · cases h
  rename_i hb
  split at h
  · split at h
    · cases h; exact ⟨w, x, t, r, hw, ht, hb, .inl ⟨‹_›, ‹_›, rfl⟩, rfl⟩
    · cases h
  · obtain ⟨rfl, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := nextA_inv h
    · exact ⟨w, x, t, r, hw, ht, hb, .inr (.inl ⟨‹_›, h1, h2, h3⟩), rfl⟩
    · exact ⟨w, x, t, r, hw, ht, hb, .inr (.inr ⟨‹_›, h1, h2, h3⟩), rfl⟩

theorem n1_iff (Q : List Sh) (c : Nat) (h : c < Q.length) :
    (Q[c] == .ls && !hasLs (((Sh.nt :: Q).take (c + 1)).map some)) = true ↔ FirstLs Q c := by
  have e : hasLs (((Sh.nt :: Q).take (c + 1)).map some) = hasLs ((Q.take c).map some) := by
    simp [hasLs, List.take_succ_cons]
  rw [e]
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, hasLs_false_iff]
  unfold FirstLs
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [List.getElem?_eq_getElem h, h1], fun j hj => ?_⟩
    have := h2 j (by simp; omega)
    rwa [List.getElem?_take, ite_eq_left hj] at this
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [List.getElem?_eq_getElem h] at h1; simpa using h1, fun j hj => ?_⟩
    simp at hj
    rw [List.getElem?_take, ite_eq_left (by omega)]; exact h2 j (by omega)

theorem mkEnv_cons (start : Nat) (p : Ps) (ps : List Ps) (x : List Nat) (ns : List (List Nat)) :
    mkEnv start (p :: ps) (x :: ns) = (mkEnv (start + p.width) ps ns).map fun e => (x, start, p) :: e := by
  rw [mkEnv]

theorem armPat_bind (x : List Nat) (r : List Tok) :
    armPat 0 (.k 15 :: .id x :: r) = (armPat 0 r).map fun (l, r') => (x :: l, r') := by rw [armPat]

theorem armBd_eq (ps : List Ps) (hfuel : ∀ p ∈ ps, p ≠ .fuel)
    (hinp : ∀ (i : Nat) (h : i < ps.length), (ps[i] = .inp ↔ FirstLs (ps.map psCode) i)) {st : St} {c : Nat} {w : Sh} {x : List Nat}
    (hP : st.cur.params = .nt :: ps.map psCode) (hc : c < ps.length) (hw : st.cur.params[c + 1]? = some w) :
    armBd st (c + 1) x w = toBd (x, st.sslot, ps[c]) ∧ (if (armBd st (c + 1) x w).inp then st.sslot else st.sslot + w.width) = st.sslot + ps[c].width := by
  have hwc : w = psCode ps[c] := by rw [hP] at hw; simp [hc] at hw; exact hw.symm
  have hbd : armBd st (c + 1) x w = toBd (x, st.sslot, ps[c]) := by
    simp only [armBd, toBd, hwc]
    congr 1
    rw [hP]
    have := n1_iff (ps.map psCode) c (by simpa using hc)
    simp only [List.getElem_map] at this
    rw [Bool.eq_iff_iff, this, ← hinp c hc]; simp
  refine ⟨hbd, ?_⟩
  rw [hbd]; simp only [toBd, hwc]
  have := Ps.width_code (hfuel _ (List.getElem_mem hc))
  split <;> simp_all

/-- **arm binders** (76): `x₁ , … , x_k =>` bind the parameters `c+1 …` exactly as `armPat` + `mkEnv` -/
theorem armBind_spec (ps : List Ps) (hfuel : ∀ p ∈ ps, p ≠ .fuel)
    (hinp : ∀ (i : Nat) (h : i < ps.length), (ps[i] = .inp ↔ FirstLs (ps.map psCode) i)) :
    ∀ n {stp : Bool} {c : Nat} {ks : List Frame} {st fin : St}, st.cur.params = .nt :: ps.map psCode → c < ps.length → st.cur.kd ≤ c + 1 →
      StarN n (.armBind stp (c + 1) :: ks, st) ([], fin) →
      ∃ names env r n' sl, n' < n ∧ armPat 0 (.k 15 :: st.toks) = some (names, r) ∧
        mkEnv st.sslot (ps.drop c) names = some env ∧ (∀ x ∈ names, findB st.binds x = none) ∧ names.Nodup ∧
        r.length < st.toks.length ∧
        StarN n' (armK stp ++ ks, { st with toks := r, binds := st.binds ++ env.map toBd, sslot := sl }) ([], fin) ∧
        Star (.armBind stp (c + 1) :: ks, st) (armK stp ++ ks, { st with toks := r, binds := st.binds ++ env.map toBd, sslot := sl }) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro stp c ks st fin hP hc hkd h
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | m + 1, h =>
  obtain ⟨k, st1, hs, h1⟩ := h.head
  obtain ⟨w, x, t, r, hw, ht, hb, hk, rfl⟩ := armBind_inv hs
  obtain ⟨hbd, hsl⟩ := armBd_eq ps hfuel hinp hP hc hw (x := x)
  rcases hk with ⟨hk, _⟩ | ⟨_, hlt, rfl, rfl⟩ | ⟨_, hlt, rfl, rfl⟩
  · omega
  · -- more binders
    have hc1 : c + 1 < ps.length := by rw [hP] at hlt; simpa using hlt
    obtain ⟨names, env, r', n', sl, hn', hpat, henv, hfr, hnd, hlt', h2, hT2⟩ :=
      ih m (by omega) (by exact hP) hc1 (by show st.cur.kd ≤ _; omega) h1
    simp only at hpat henv hfr hlt' h2 hT2
    rw [hsl] at henv
    refine ⟨x :: names, (x, st.sslot, ps[c]) :: env, r', n', sl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht, armPat_bind, hpat]; rfl
    · rw [List.drop_eq_getElem_cons hc, mkEnv_cons, henv]; rfl
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hb
      · have := hfr y hy
        rw [findB_push] at this
        split at this
        · cases this
        · exact this
    · refine List.nodup_cons.mpr ⟨fun hx => ?_, hnd⟩
      have := hfr x hx
      rw [findB_push] at this
      simp [armBd] at this
    · rw [ht]; simp; omega
    · rw [hbd] at h2; simpa using h2
    · have := (Star.one (fs := ks) hs).trans hT2
      rw [hbd] at this; simpa using this
  · -- the last binder
    have hc1 : c + 1 = ps.length := by rw [hP] at hlt; simp at hlt; omega
    have hdrop : ps.drop c = [ps[c]] := by
      rw [List.drop_eq_getElem_cons hc, List.drop_eq_nil_of_le (by omega)]
    refine ⟨[x], [(x, st.sslot, ps[c])], r, m, st.sslot + ps[c].width, by omega, ?_, ?_, ?_, by simp, ?_, ?_, ?_⟩
    · rw [ht, armPat_bind, armPat]; rfl
    · rw [hdrop, mkEnv_cons, mkEnv]; rfl
    · intro y hy; simp at hy; subst hy; exact hb
    · rw [ht]; simp; omega
    · rw [hsl, hbd] at h1; simpa using h1
    · have := Star.one (fs := ks) hs
      rw [hsl, hbd] at this; simpa using this

/-- name resolution in an arm: the spec env (reversed `mkEnv`) is the machine's `toBd` bindings -/
theorem env_toBd (env : List (List Nat × Nat × Ps)) (h : ∀ e ∈ env, e.2.2 ≠ .fuel ∧ psCode e.2.2 ≠ .nt) (x : List Nat) :
    findEnv env.reverse x = (findB (env.map toBd) x).bind fun bd => (bdPs bd).map fun p => (bd.slot, p) := by
  unfold findEnv findB
  rw [← List.map_reverse, List.find?_map]
  have hf : ((fun b : Bd => b.name == x) ∘ toBd) = fun e => e.1 == x := by funext e; rfl
  rw [hf]
  cases hfd : env.reverse.find? (fun e => e.1 == x) with
  | none => rfl
  | some e =>
    have hm : e ∈ env := List.mem_reverse.mp (List.mem_of_find?_eq_some hfd)
    obtain ⟨h1, h2⟩ := h e hm
    have := bdPs_toBd h1 h2
    obtain ⟨y, sl, p⟩ := e
    simp only [Option.map_some, Option.bind_some, this]; rfl

/-- the fuel binder of a step arm -/
def nbBd (nb : List Nat) : Bd := ⟨nb, 0, some .nt, false⟩

theorem findB_cons_front (bd : Bd) (bs : List Bd) (x : List Nat) :
    findB (bd :: bs) x = match findB bs x with | some b => some b | none => if bd.name == x then some bd else none := by
  unfold findB
  simp only [List.reverse_cons, List.find?_append, List.find?_cons, List.find?_nil]
  cases bs.reverse.find? (fun b => b.name == x) <;> simp
  cases h : bd.name == x <;> simp_all

theorem findB_toBd_none {env : List (List Nat × Nat × Ps)} {x : List Nat} (h : ∀ e ∈ env, e.1 ≠ x) :
    findB (env.map toBd) x = none := by
  unfold findB
  rw [← List.map_reverse, List.find?_map]
  simp only [Option.map_eq_none_iff, List.find?_eq_none]
  intro e he; have := h e (List.mem_reverse.mp he); simpa [toBd] using this

/-- name resolution in a step arm: the fuel binder (innermost in the spec, outermost in the machine; names distinct) -/
theorem env_step (nb : List Nat) (env : List (List Nat × Nat × Ps)) (h : ∀ e ∈ env, e.2.2 ≠ .fuel ∧ psCode e.2.2 ≠ .nt)
    (hd : ∀ e ∈ env, e.1 ≠ nb) (x : List Nat) :
    findEnv ((nb, 0, .fuel) :: env.reverse) x =
      (findB (nbBd nb :: env.map toBd) x).bind fun bd => (bdPs bd).map fun p => (bd.slot, p) := by
  rw [findEnv_cons, findB_cons_front]
  by_cases hx : nb = x
  · subst hx
    rw [findB_toBd_none hd]; simp [nbBd, bdPs]
  · have : (nb == x) = false := by simpa using hx
    simp only [this, Bool.false_eq_true, ite_false]
    rw [env_toBd env h x]
    cases findB (env.map toBd) x <;> simp [nbBd, this]

/-! ## the counter at its place in a pattern -/
theorem mkEnv_append : ∀ (p : List Ps) {q : List Ps} {s : Nat} {n m : List (List Nat)} {e1 e2 : List (List Nat × Nat × Ps)},
    mkEnv s p n = some e1 → mkEnv (s + (p.map Ps.width).sum) q m = some e2 → mkEnv s (p ++ q) (n ++ m) = some (e1 ++ e2)
  | [], _, _, [], _, _, _, h1, h2 => by simp [mkEnv] at h1; subst h1; simpa using h2
  | [], _, _, _ :: _, _, _, _, h1, _ => by simp [mkEnv] at h1
  | _ :: _, _, _, [], _, _, _, h1, _ => by simp [mkEnv] at h1
  | a :: p, q, s, x :: n, m, e1, e2, h1, h2 => by
    rw [mkEnv_cons] at h1
    obtain ⟨e, h3, rfl⟩ := Option.map_eq_some_iff.mp h1
    simp only [List.cons_append]
    rw [mkEnv_cons, mkEnv_append p h3 (by simp only [List.map_cons, List.sum_cons] at h2; rw [Nat.add_assoc]; exact h2)]; rfl

theorem mkEnv_names : ∀ (p : List Ps) {s : Nat} {n : List (List Nat)} {e : List (List Nat × Nat × Ps)}, mkEnv s p n = some e → e.map (·.1) = n
  | [], _, [], _, h => by simp [mkEnv] at h; subst h; rfl
  | [], _, _ :: _, _, h => by simp [mkEnv] at h
  | _ :: _, _, [], _, h => by simp [mkEnv] at h
  | a :: p, s, x :: n, e, h => by
    rw [mkEnv_cons] at h
    obtain ⟨e', h3, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [mkEnv_names p h3]

theorem findB_app_none {a b : List Bd} {x : List Nat} : findB (a ++ b) x = none ↔ findB a x = none ∧ findB b x = none := by
  unfold findB; rw [List.reverse_append, List.find?_append]
  cases b.reverse.find? (fun b => b.name == x) <;> simp

theorem findB_env_none {env : List (List Nat × Nat × Ps)} {x : List Nat} : findB (env.map toBd) x = none ↔ x ∉ env.map (·.1) := by
  constructor
  · intro h hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    unfold findB at h
    rw [List.find?_eq_none] at h
    exact h (toBd e) (List.mem_reverse.mpr (List.mem_map_of_mem he)) (by simp [toBd])
  · intro h; exact findB_toBd_none fun e he hx => h (hx ▸ List.mem_map_of_mem he)

/-- the binders before the counter -/
theorem armPre_run (ps : List Ps) (hfuel : ∀ p ∈ ps, p ≠ .fuel)
    (hinp : ∀ (i : Nat) (h : i < ps.length), (ps[i] = .inp ↔ FirstLs (ps.map psCode) i)) :
    ∀ m {n : Nat} {stp : Bool} {c : Nat} {ks : List Frame} {st fin : St}, st.cur.params = .nt :: ps.map psCode → st.cur.kd = c + m + 2 → c + m < ps.length →
      StarN n (.armBind stp (c + 1) :: ks, st) ([], fin) →
      ∃ names env r n', n' < n ∧ armPre (m + 1) st.toks = some (names, r) ∧ mkEnv st.sslot ((ps.drop c).take (m + 1)) names = some env ∧
        (∀ x ∈ names, findB st.binds x = none) ∧ names.Nodup ∧ r.length < st.toks.length ∧
        StarN n' (.armCnt stp (c + m + 2) :: ks, { st with toks := r, binds := st.binds ++ env.map toBd, sslot := st.sslot + (((ps.drop c).take (m + 1)).map Ps.width).sum }) ([], fin) ∧
        Star (.armBind stp (c + 1) :: ks, st)
          (.armCnt stp (c + m + 2) :: ks, { st with toks := r, binds := st.binds ++ env.map toBd, sslot := st.sslot + (((ps.drop c).take (m + 1)).map Ps.width).sum }) := by
  intro m
  induction m with
  | zero =>
    intro n stp c ks st fin hP hkd hc h
    match n, h with
    | 0, h => exact absurd h.zero_nil.1 (by simp)
    | m' + 1, h =>
    obtain ⟨k, st1, hs, h1⟩ := h.head
    obtain ⟨w, x, t, r, hw, ht, hb, hk, rfl⟩ := armBind_inv hs
    obtain ⟨hbd, hsl⟩ := armBd_eq ps hfuel hinp hP (by omega) hw (x := x)
    rcases hk with ⟨_, rfl, rfl⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
    case inr.inl => omega
    case inr.inr => omega
    have hd1 : (ps.drop c).take 1 = [ps[c]] := by rw [List.drop_eq_getElem_cons (by omega)]; rfl
    rw [hsl, hbd] at h1
    refine ⟨[x], [(x, st.sslot, ps[c])], r, m', by omega, ?_, ?_, ?_, by simp, ?_, ?_, ?_⟩
    · rw [ht]; rfl
    · rw [hd1, mkEnv_cons, mkEnv]; rfl
    · intro y hy; simp at hy; subst hy; exact hb
    · rw [ht]; simp; omega
    · rw [hd1]; simpa using h1
    · have := Star.one (fs := ks) hs
      rw [hsl, hbd] at this; rw [hd1]; simpa using this
  | succ m ih =>
    intro n stp c ks st fin hP hkd hc h
    match n, h with
    | 0, h => exact absurd h.zero_nil.1 (by simp)
    | m' + 1, h =>
    obtain ⟨k, st1, hs, h1⟩ := h.head
    obtain ⟨w, x, t, r, hw, ht, hb, hk, rfl⟩ := armBind_inv hs
    obtain ⟨hbd, hsl⟩ := armBd_eq ps hfuel hinp hP (by omega) hw (x := x)
    have hpl : st.cur.params.length = ps.length + 1 := by rw [hP]; simp
    rcases hk with ⟨hk, _⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, hk, _⟩
    case inl => omega
    case inr.inr => omega
    obtain ⟨names, env, r', n', hn', hpat, henv, hfr, hnd, hlt', h2, hT2⟩ := ih (c := c + 1) (by exact hP) (by show st.cur.kd = _; omega) (by omega) h1
    simp only at hpat henv hfr hlt' h2 hT2
    rw [hsl] at henv h2 hT2
    rw [hbd] at h2 hT2
    have hd1 : (ps.drop c).take (m + 1 + 1) = ps[c] :: (ps.drop (c + 1)).take (m + 1) := by rw [List.drop_eq_getElem_cons (by omega)]; rfl
    have e1 : c + 1 + m + 2 = c + (m + 1) + 2 := by omega
    rw [e1] at h2 hT2
    refine ⟨x :: names, (x, st.sslot, ps[c]) :: env, r', n', by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht, armPre, hpat]; rfl
    · rw [hd1, mkEnv_cons, henv]; rfl
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hb
      · exact (findB_app_none.mp (hfr y hy)).1
    · refine List.nodup_cons.mpr ⟨fun hx => ?_, hnd⟩
      have := (findB_app_none.mp (hfr x hx)).2
      simp [findB, armBd] at this
    · rw [ht]; simp; omega
    · rw [hd1]; simpa [Nat.add_assoc] using h2
    · have := (Star.one (fs := ks) hs).trans (by rw [hsl, hbd]; exact hT2)
      rw [hd1]; simpa [Nat.add_assoc] using this

/-- the first task of an arm, up to the counter's pattern -/
theorem armStart_run {ps : List Ps} (hfuel : ∀ p ∈ ps, p ≠ .fuel)
    (hinp : ∀ (i : Nat) (h : i < ps.length), (ps[i] = .inp ↔ FirstLs (ps.map psCode) i))
    {n j : Nat} {stp : Bool} {ks : List Frame} {st fin : St} (hP : st.cur.params = .nt :: ps.map psCode) (hkd : st.cur.kd = j + 1) (hj : j ≤ ps.length)
    (hb : st.binds = []) (h : StarN n ((if st.cur.kd = 1 then .armCnt stp 1 else .armBind stp 1) :: ks, st) ([], fin)) :
    ∃ names env r n', n' ≤ n ∧ armPre j st.toks = some (names, r) ∧ mkEnv st.sslot (ps.take j) names = some env ∧ names.Nodup ∧ r.length ≤ st.toks.length ∧
      StarN n' (.armCnt stp (j + 1) :: ks, { st with toks := r, binds := env.map toBd, sslot := st.sslot + ((ps.take j).map Ps.width).sum }) ([], fin) ∧
      Star ((if st.cur.kd = 1 then .armCnt stp 1 else .armBind stp 1) :: ks, st)
        (.armCnt stp (j + 1) :: ks, { st with toks := r, binds := env.map toBd, sslot := st.sslot + ((ps.take j).map Ps.width).sum }) := by
  cases j with
  | zero =>
    rw [ite_eq_left (by omega)] at h ⊢
    have e : ({ st with toks := st.toks, binds := List.map toBd [], sslot := st.sslot + ((ps.take 0).map Ps.width).sum } : St) = st := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := st; simp at hb ⊢; exact hb
    exact ⟨[], [], st.toks, n, Nat.le_refl _, rfl, by simp [mkEnv], by simp, Nat.le_refl _, by rw [e]; exact h, by rw [e]; exact .refl _⟩
  | succ m =>
    rw [ite_eq_right (by omega)] at h ⊢
    obtain ⟨names, env, r, n', hn', h1, h2, _, h4, h5, h6, h7⟩ := armPre_run ps hfuel hinp m (c := 0) hP (by omega) (by omega) h
    rw [hb] at h6 h7
    simp only [Nat.zero_add, List.drop_zero, List.nil_append] at h2 h6 h7
    exact ⟨names, env, r, n', by omega, h1, h2, h4, by omega, h6, h7⟩

/-- the binders after the counter -/
theorem armPost_run {ps : List Ps} (hfuel : ∀ p ∈ ps, p ≠ .fuel)
    (hinp : ∀ (i : Nat) (h : i < ps.length), (ps[i] = .inp ↔ FirstLs (ps.map psCode) i))
    {n j : Nat} {stp : Bool} {t : Tok} {k ks : List Frame} {st st' fin : St} (hP : st.cur.params = .nt :: ps.map psCode) (hkd : st.cur.kd = j + 1) (hj : j ≤ ps.length)
    (hs : nextA stp (j + 1) t st = some (k, st')) (h : StarN n (k ++ ks, st') ([], fin)) :
    ∃ names env r n' sl, n' ≤ n ∧ armPat 0 (t :: st.toks) = some (names, r) ∧ mkEnv st.sslot (ps.drop j) names = some env ∧
      (∀ x ∈ names, findB st.binds x = none) ∧ names.Nodup ∧ r.length ≤ st.toks.length ∧
      StarN n' (armK stp ++ ks, { st with toks := r, binds := st.binds ++ env.map toBd, sslot := sl }) ([], fin) ∧
      Star (k ++ ks, st') (armK stp ++ ks, { st with toks := r, binds := st.binds ++ env.map toBd, sslot := sl }) := by
  have hpl : st.cur.params.length = ps.length + 1 := by rw [hP]; simp
  obtain ⟨hst, hc⟩ := nextA_inv hs
  have hst := hst.symm
  subst hst
  rcases hc with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
  · obtain ⟨names, env, r, n', sl, hn', a1, a2, a3, a4, a5, a6, a7⟩ := armBind_spec ps hfuel hinp n hP (c := j) (by omega) (by omega) h
    exact ⟨names, env, r, n', sl, by omega, a1, a2, a3, a4, by omega, a6, a7⟩
  · have e : ({ st with toks := st.toks, binds := st.binds ++ List.map toBd [], sslot := st.sslot } : St) = st := by simp
    exact ⟨[], [], st.toks, n, st.sslot, Nat.le_refl _, by rw [armPat], by rw [List.drop_eq_nil_of_le (by omega)]; rfl, by simp, by simp, Nat.le_refl _,
      by rw [e]; exact h, by rw [e]; exact .refl _⟩

theorem nodup_app {ps : List Ps} {s0 : Nat} {a b : List (List Nat)} {ea : List (List Nat × Nat × Ps)} {L R : List Bd} (ha : a.Nodup) (hb : b.Nodup)
    (he : mkEnv s0 ps a = some ea) (hf : ∀ x ∈ b, findB (L ++ ea.map toBd ++ R) x = none) : (a ++ b).Nodup := by
  rw [List.nodup_append]
  refine ⟨ha, hb, fun x hx y hy e => ?_⟩
  subst e
  have := (findB_app_none.mp (findB_app_none.mp (hf x hy)).1).2
  rw [findB_env_none, mkEnv_names _ he] at this
  exact this hx

/-- **the zero arm's pattern** -/
theorem armZ_run {ps : List Ps} (hfuel : ∀ p ∈ ps, p ≠ .fuel)
    (hinp : ∀ (i : Nat) (h : i < ps.length), (ps[i] = .inp ↔ FirstLs (ps.map psCode) i))
    {n j : Nat} {ks : List Frame} {st fin : St} (hP : st.cur.params = .nt :: ps.map psCode) (hkd : st.cur.kd = j + 1) (hj : j ≤ ps.length)
    (hb : st.binds = []) {f : Frame} (hf : f = if st.cur.kd = 1 then .armCnt false 1 else .armBind false 1) (h : StarN n (f :: ks, st) ([], fin)) :
    ∃ z0 r2 z1 r3 env n' sl, n' < n ∧ armPre j st.toks = some (z0, .num 0 :: r2) ∧ armPat 0 r2 = some (z1, r3) ∧ mkEnv st.sslot ps (z0 ++ z1) = some env ∧
      (z0 ++ z1).Nodup ∧ r3.length < st.toks.length ∧
      StarN n' (armK false ++ ks, { st with toks := r3, binds := env.map toBd, sslot := sl }) ([], fin) ∧
      Star (f :: ks, st) (armK false ++ ks, { st with toks := r3, binds := env.map toBd, sslot := sl }) := by
  subst hf
  obtain ⟨z0, e0, r0, n0, hn0, a1, a2, a3, a4, a5, a6⟩ := armStart_run hfuel hinp hP hkd hj hb h
  match n0, a5 with
  | 0, a5 => exact absurd a5.zero_nil.1 (by simp)
  | n1 + 1, a5 =>
  obtain ⟨k, st1, hs, h1⟩ := a5.head
  have hs0 := hs
  simp only [stepF] at hs
  split at hs
  case h_2 => cases hs
  rename_i t r2 _
  obtain ⟨z1, e1, r3, n2, sl, hn2, b1, b2, b3, b4, b5, b6, b7⟩ := armPost_run hfuel hinp (by exact hP) (by exact hkd) hj hs h1
  simp only at b1 b2 b3 b5 b6 b7
  refine ⟨z0, t :: r2, z1, r3, e0 ++ e1, n2, sl, by omega, a1, b1, ?_, nodup_app (L := []) (R := []) a3 b4 a2 (by simpa using b3), by simp at a4; omega, ?_, ?_⟩
  · have := mkEnv_append (ps.take j) a2 b2; rwa [List.take_append_drop] at this
  · simpa using b6
  · have := a6.trans ((Star.one (fs := ks) hs0).trans b7); simpa using this

/-- **the step arm's pattern** -/
theorem armS_run {ps : List Ps} (hfuel : ∀ p ∈ ps, p ≠ .fuel)
    (hinp : ∀ (i : Nat) (h : i < ps.length), (ps[i] = .inp ↔ FirstLs (ps.map psCode) i))
    {n j : Nat} {ks : List Frame} {st fin : St} (hP : st.cur.params = .nt :: ps.map psCode) (hkd : st.cur.kd = j + 1) (hj : j ≤ ps.length)
    (hb : st.binds = []) {f : Frame} (hf : f = if st.cur.kd = 1 then .armCnt true 1 else .armBind true 1) (h : StarN n (f :: ks, st) ([], fin)) :
    ∃ s0 nb r5 s1 r6 envA envB n' sl, n' < n ∧ armPre j st.toks = some (s0, .id nb :: .k 10 :: .num 1 :: r5) ∧ armPat 0 r5 = some (s1, r6) ∧
      mkEnv st.sslot ps (s0 ++ s1) = some (envA ++ envB) ∧ (nb :: (s0 ++ s1)).Nodup ∧ r6.length < st.toks.length ∧
      StarN n' (armK true ++ ks, { st with toks := r6, binds := envA.map toBd ++ nbBd nb :: envB.map toBd, sslot := sl }) ([], fin) ∧
      Star (f :: ks, st)
        (armK true ++ ks, { st with toks := r6, binds := envA.map toBd ++ nbBd nb :: envB.map toBd, sslot := sl }) := by
  subst hf
  obtain ⟨s0, e0, r0, n0, hn0, a1, a2, a3, a4, a5, a6⟩ := armStart_run hfuel hinp hP hkd hj hb h
  match n0, a5 with
  | 0, a5 => exact absurd a5.zero_nil.1 (by simp)
  | n1 + 1, a5 =>
  obtain ⟨k, st1, hs, h1⟩ := a5.head
  have hs0 := hs
  simp only [stepF] at hs
  split at hs
  case h_2 => cases hs
  rename_i nb t r5 _
  split at hs
  · cases hs
  rename_i hnb
  obtain ⟨s1, e1, r6, n2, sl, hn2, b1, b2, b3, b4, b5, b6, b7⟩ := armPost_run hfuel hinp (by exact hP) (by exact hkd) hj hs h1
  simp only at b1 b2 b3 b5 b6 b7
  refine ⟨s0, nb, t :: r5, s1, r6, e0, e1, n2, sl, by omega, a1, b1, ?_, ?_, by simp at a4; omega, ?_, ?_⟩
  · have := mkEnv_append (ps.take j) a2 b2; rwa [List.take_append_drop] at this
  · refine List.nodup_cons.mpr ⟨fun hx => ?_, nodup_app (L := []) (R := [nbBd nb]) a3 b4 a2 (by simpa [nbBd] using b3)⟩
    rcases List.mem_append.mp hx with hx | hx
    · rw [findB_env_none, mkEnv_names _ a2] at hnb; exact hnb hx
    · have := (findB_app_none.mp (b3 nb hx)).2; simp [findB] at this
  · simpa [nbBd] using b6
  · have := a6.trans ((Star.one (fs := ks) hs0).trans b7); simpa [nbBd] using this

/-- a binder may move to the front when no binder before it has its name -/
theorem findB_front {A B : List Bd} {b : Bd} (h : findB A b.name = none) (x : List Nat) : findB (A ++ b :: B) x = findB (b :: (A ++ B)) x := by
  have e : ∀ L : List Bd, findB L x = L.reverse.find? (fun b => b.name == x) := fun _ => rfl
  simp only [e, List.reverse_append, List.reverse_cons, List.append_assoc, List.find?_append]
  cases B.reverse.find? (fun b => b.name == x) with
  | some _ => rfl
  | none =>
    simp only [Option.none_or, List.find?_cons, List.find?_nil]
    cases hx : b.name == x with
    | true =>
      have : b.name = x := by simpa using hx
      rw [← this, show A.reverse.find? (fun c => c.name == b.name) = none from h]; rfl
    | false => simp

/-- name resolution in a step arm, the counter's binder at its place -/
theorem env_stepA (nb : List Nat) (A B : List (List Nat × Nat × Ps)) (h : ∀ e ∈ A ++ B, e.2.2 ≠ .fuel ∧ psCode e.2.2 ≠ .nt)
    (hd : ∀ e ∈ A ++ B, e.1 ≠ nb) (x : List Nat) :
    findEnv ((nb, 0, .fuel) :: (A ++ B).reverse) x =
      (findB (A.map toBd ++ nbBd nb :: B.map toBd) x).bind fun bd => (bdPs bd).map fun p => (bd.slot, p) := by
  rw [findB_front (findB_toBd_none fun e he => hd e (List.mem_append_left _ he)), ← List.map_append]
  exact env_step nb (A ++ B) h hd x

/-- the context of an arm (from the def-start context `hD` and the arm's name resolution `henv`) -/
theorem cxRel_arm {st0 st : St} {defs : List DefI} {E : List (List Nat × Nat × Ps)} {self : Option (List Nat × List Ps)} {sres : Sh} {sj : Nat}
    (hD : CxRel st0 { defs := defs, env := [], self := none }) (hd : st.defs = st0.defs)
    (htyped : ∀ x bd, findB st.binds x = some bd → bd.sh.isSome)
    (hinp : ∀ x bd, findB st.binds x = some bd → bd.inp = true → bd.sh = some .ls)
    (henv : ∀ x, findEnv E x = (findB st.binds x).bind fun bd => (bdPs bd).map fun p => (bd.slot, p))
    (hself : ∀ sn sps, self = some (sn, sps) → findDef defs sn = none)
    (harm : st.arm = true → ∃ sps, self = some (st.cur.name, sps) ∧ sps ≠ [] ∧
      sps.map psCode = st.cur.params.tail ∧
      (∀ (i : Nat) (h : i < sps.length), (sps[i] = .inp ↔ FirstLs st.cur.params.tail i)) ∧ (∀ p ∈ sps, p ≠ .sh .nt) ∧
      st.cur.res = some sres ∧ st.cur.kd = sj + 1 ∧ sj ≤ sps.length) :
    CxRel st { defs := defs, env := E, self := self, sres := sres, sj := sj } :=
  ⟨htyped, hinp, henv, fun x => by rw [hd]; exact hD.defs x, fun x j di hx => by rw [hd]; exact hD.row x j di hx, hself, harm,
    by rw [hd]; exact hD.dlen⟩

theorem toBd_typed {env : List (List Nat × Nat × Ps)} {pre : List Bd} (hpre : ∀ b ∈ pre, b.sh.isSome ∧ b.inp = false)
    {x : List Nat} {bd : Bd} (h : findB (pre ++ env.map toBd) x = some bd) : bd.sh.isSome ∧ (bd.inp = true → bd.sh = some .ls) := by
  unfold findB at h
  have hm := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨h1, h2⟩ := hpre bd hm; exact ⟨h1, fun e => by rw [h2] at e; cases e⟩
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hm
    obtain ⟨y, sl, p⟩ := e
    refine ⟨rfl, fun hi => ?_⟩
    cases p <;> simp_all [toBd, psCode]

theorem eraseDups_of_nodup {α : Type} [BEq α] [LawfulBEq α] : ∀ {l : List α}, l.Nodup → l.eraseDups = l
  | [], _ => rfl
  | a :: as, h => by
    rw [List.eraseDups_cons]
    obtain ⟨ha, has⟩ := List.nodup_cons.mp h
    have hf : as.filter (fun b => !b == a) = as := by
      rw [List.filter_eq_self]; intro b hb; simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
      intro e; subst e; exact ha hb
    rw [hf, eraseDups_of_nodup has]

theorem startA_inv {stp st k st'} (h : startA stp st = some (k, st')) :
    ∃ r, st.toks = .k 18 :: r ∧ k = [if st.cur.kd = 1 then .armCnt stp 1 else .armBind stp 1] ∧ st' = { st with toks := r, binds := [], sslot := 1 } := by
  unfold startA at h
  split at h
  · cases h; exact ⟨_, ‹_›, rfl, rfl⟩
  · cases h

theorem armsStart_inv {st k st'} (h : stepF .armsStart st = some (k, st')) :
    st.ty ≠ some .nt ∧ ∃ r, st.toks = .k 18 :: r ∧ k = [if st.cur.kd = 1 then .armCnt false 1 else .armBind false 1] ∧
      st' = { st with cur := { st.cur with res := st.ty }, nx := st.cur.npw, toks := r, binds := [], sslot := 1 } := by
  simp only [stepF] at h
  split at h
  · cases h
  · obtain ⟨r, h1, h2, h3⟩ := startA_inv h
    exact ⟨‹_›, r, h1, h2, h3⟩

theorem zeroDone_inv {st k st'} (h : stepF .zeroDone st = some (k, st')) :
    ∃ z rest r, st.vals = z :: rest ∧ z.sh = st.cur.res ∧ st.toks = .k 18 :: r ∧
      k = [if st.cur.kd = 1 then .armCnt true 1 else .armBind true 1] ∧ st' = { st with toks := r, binds := [], arm := true, sslot := 1 } := by
  simp only [stepF] at h
  split at h
  · rename_i z rest hv
    split at h
    · obtain ⟨r, h1, h2, h3⟩ := startA_inv h
      exact ⟨z, rest, r, hv, ‹_›, h1, h2, h3⟩
    · cases h
  · cases h

theorem mkLoop_inv {st k st'} (h : stepF .mkLoop st = some (k, st')) :
    ∃ s z rest, st.vals = s :: z :: rest ∧ s.sh = st.cur.res ∧ k = [] ∧
      st' = { st with vals := RN.mk 10 0 0 st.cur.res false [z, s] :: rest,
                      arena := st.arena ++ [RN.mk 10 0 0 st.cur.res false [z, s]] } := by
  simp only [stepF] at h
  split at h
  · rename_i s rest hv
    split at h
    · rename_i hs
      obtain ⟨st2, hm, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hl, rfl⟩ := mkNode_inv hm
      rw [hv] at hl ⊢
      match rest, hl with
      | z :: rest, _ => exact ⟨s, z, rest, rfl, hs, rfl, by simp⟩
    · cases h
  · cases h

theorem pArrows_noLs : ∀ f ts l r, pArrows f ts = some (l, r) → ∀ t ∈ l, t ≠ .sh .ls := by
  intro f
  induction f with
  | zero => intro ts l r h; simp [pArrows] at h
  | succ f ih =>
    intro ts l r h t ht
    rw [pArrows_succ] at h
    obtain ⟨⟨t0, r0⟩, h0, h1⟩ := Option.bind_eq_some_iff.mp h
    have hn0 := (pTy_noLs f).2 ts t0 r0 h0
    simp only at h1
    split at h1
    · obtain ⟨⟨l', r'⟩, h2, h3⟩ := Option.map_eq_some_iff.mp h1
      simp only [Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hn0
      · exact ih _ _ _ h2 t ht
    · simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
      simp at ht; subst ht; exact hn0

theorem sk_codes : ∀ (u : Bool) (ts : List TyR), (stateKinds u ts).map psCode = ts.map trRes
  | _, [] => rfl
  | u, t :: ts => by
    simp only [stateKinds, List.map_cons, sk_codes _ ts]
    congr 1
    cases t with
    | sh s => rfl
    | lst => cases u <;> rfl

theorem sk_nofuel : ∀ (u : Bool) (ts : List TyR), ∀ p ∈ stateKinds u ts, p ≠ .fuel
  | _, [], p, h => by simp [stateKinds] at h
  | u, t :: ts, p, h => by
    simp only [stateKinds, List.mem_cons] at h
    rcases h with rfl | h
    · cases t with
      | sh s => simp [pickPs]
      | lst => cases u <;> simp [pickPs]
    · exact sk_nofuel _ ts p h

theorem sk_nont (u : Bool) (ts : List TyR) (h : ∀ t ∈ ts, trRes t ≠ .nt) : ∀ p ∈ stateKinds u ts, p ≠ .sh .nt := by
  intro p hp e; subst e
  have : Sh.nt ∈ (stateKinds u ts).map psCode := List.mem_map.mpr ⟨_, hp, rfl⟩
  rw [sk_codes] at this
  obtain ⟨t, ht, e⟩ := List.mem_map.mp this
  exact h t ht e

theorem foldl_add_gen (l : List Nat) (a : Nat) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons, List.sum_cons]; rw [ih]; omega

theorem foldl_add_eq_sum (l : List Nat) : l.foldl (· + ·) 0 = l.sum := by
  rw [foldl_add_gen]; simp

theorem mkEnv_mem : ∀ (s : Nat) (ps : List Ps) (ns : List (List Nat)) (env : List (List Nat × Nat × Ps)),
    mkEnv s ps ns = some env → ∀ e ∈ env, e.2.2 ∈ ps ∧ e.1 ∈ ns
  | _, [], [], env, h => by simp [mkEnv] at h; subst h; simp
  | _, [], _ :: _, _, h => by simp [mkEnv] at h
  | _, _ :: _, [], _, h => by simp [mkEnv] at h
  | s, p :: ps, x :: ns, env, h => by
    rw [mkEnv_cons] at h
    obtain ⟨e', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · obtain ⟨a, b⟩ := mkEnv_mem _ ps ns e' h1 e he; exact ⟨by simp [a], by simp [b]⟩

theorem tyOk_of {v : RN} {t : Ty} {s : Sh} (h : TyRel v t) (hb : t ≠ .bot) (hi : v.isInp = false) (hs : v.sh = some s) :
    tyOk s t = true := by
  cases t with
  | s s' => rw [h.1] at hs; cases hs; simp [tyOk]
  | lit => rw [h.1] at hs; cases hs; rfl
  | inp => rw [h.1] at hi; cases hi
  | bot => exact absurd rfl hb

theorem join_s_of {v : RN} {t : Ty} {s : Sh} (h : TyRel v t) (hi : v.isInp = false) (hs : v.sh = some s) :
    ∃ x, t.join (.s s) = some (.s x) := by
  cases t with
  | s s' => rw [h.1] at hs; cases hs; exact ⟨s, by simp [Ty.join]⟩
  | lit => rw [h.1] at hs; cases hs; exact ⟨.uw, rfl⟩
  | inp => rw [h.1] at hi; cases hi
  | bot => exact ⟨s, rfl⟩

theorem loopNode_toNd {sh : Option Sh} {z s : RN} (hz : z.isInp = false) (hs : s.isInp = false) :
    (RN.mk 10 0 0 sh false [z, s]).toNd = .loop z.toNd s.toNd := by
  rw [RN.toNd_mk]; simp [RN.toNdL, hz, hs]

/-- the `.defs` step accepts only the end of the input or the next `def` (never an operator / `)` / comma) -/
theorem defs_opNext {n : Nat} {ks : List Frame} {st fin : St} (h : StarN n (.defs :: ks, st) ([], fin)) : opNext st.toks = false := by
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | n + 1, h =>
  obtain ⟨k, st1, hs, _⟩ := h.head
  simp only [stepF] at hs
  split at hs
  · cases hs
  · split at hs
    · rename_i he; rw [he]; rfl
    · rename_i x r he; rw [he]; rfl
    · cases hs

/-- the end of a def body: the run continues at `.defs`, so no operator follows -/
theorem defEnd_opNext {n : Nat} {ks : List Frame} {st fin : St} (h : StarN n (.defEnd :: ks, st) ([], fin)) : opNext st.toks = false := by
  obtain ⟨z, n', _, _, _, _, _, _, _, h2⟩ := defEnd_tail h
  simpa using defs_opNext h2

theorem findIdx_isNt : ∀ {a b : List TyR}, (∀ u ∈ a, trRes u ≠ .nt) → (a ++ .sh .nt :: b).findIdx isNt = a.length
  | [], _, _ => by simp [List.findIdx_cons, isNt]
  | u :: a, b, h => by
    have hu : isNt u = false := by
      have := h u (by simp)
      cases u with
      | lst => rfl
      | sh w => cases w <;> first | rfl | exact absurd rfl this
    rw [List.cons_append, List.findIdx_cons, hu, findIdx_isNt fun x hx => h x (by simp [hx])]; simp

/-- **fuel-loop def** (61/73/74/75/76/1/77/76/1/79): from `def name :` (before the types) to `defEnd` -/
theorem loop_spec {n : Nat} {ks : List Frame} {st fin : St} {defs : List DefI} {name : List Nat}
    (h : StarN n (.tyAtom :: .afterColon :: ks, st) ([], fin)) (ht : ∃ st1 r, Star ([.tyAtom], st) ([], st1) ∧ st1.toks = .k 17 :: r)
    (hcur : st.cur = DefR.fresh name) (hb : st.binds = []) (hv : st.vals = []) (harm : st.arm = false)
    (hD : CxRel st { defs := defs, env := [], self := none }) (hnn : ∀ d ∈ st.defs, ShNN d.res ∧ ∀ p ∈ d.params, p.nnt = true)
    (hfresh : findDef defs name = none) :
    ∃ lp st' n', n' < n ∧ StarN n' (.defEnd :: ks, st') ([], fin) ∧
      Star (.tyAtom :: .afterColon :: ks, st) (.defEnd :: ks, st') ∧ st'.vals = [lp] ∧ st'.defs = st.defs ∧
      st'.out = st.out ∧ st'.all = st.all ∧ st'.cur.name = name ∧ st'.cur.kd ≠ 0 ∧ st'.toks.length < st.toks.length ∧
      (VT (rows st') lp → st'.nx < 2 ^ 20 → cw st'.cur.res < 2 ^ 20 →
        ∃ di : DefI, di.name = name ∧ di.params.map psCode = st'.cur.params ∧ st'.cur.res = some di.res ∧
          di.npw = st'.cur.npw ∧ (∀ (i : Nat) (h : i < di.params.length), (di.params[i] = .inp ↔ FirstLs st'.cur.params i)) ∧
          (∀ p ∈ di.params, p ≠ .sh .nt) ∧ (st'.cur.kd = di.cj + 1 ∧ di.params.head? = some .fuel) ∧ (di.res.nnt = true ∧ ∀ p ∈ st'.cur.params, p.nnt = true) ∧
          ∀ f, 4 * st.toks.length + 8 ≤ f → pDef f defs (.k 1 :: .id name :: .k 8 :: st.toks) =
            some (di, { id := defs.length, npw := st'.cur.npw, nslots := st'.nx, kind := 1, nres := di.res.width,
                        body := lp.toNd }, st'.toks)) := by
  -- the first type and `→`
  obtain ⟨t0, r0, n1, hn1, hlt0, hp0, hT0, h1, hnn0⟩ := ty_star h
  obtain ⟨r, rfl⟩ : ∃ r, r0 = .k 17 :: r := by
    obtain ⟨st1, r, e1, e2⟩ := ht
    obtain ⟨m, e1N⟩ := e1.toN
    obtain ⟨t, R, n'', _, _, hpT, e3, _⟩ := (ty_sound m).1 e1N
    obtain ⟨_, he⟩ := StarN.nil_inv e3
    have hst : st1 = st.withTy R (trRes t) := by have := congrArg Prod.snd he; simpa using this
    have := hp0 _ (Nat.le_refl _)
    rw [hpT _ (Nat.le_refl _)] at this; cases this
    subst hst
    exact ⟨r, e2⟩
  match n1, h1 with
  | 0, h1 => exact absurd h1.zero_nil.1 (by simp)
  | m1 + 1, h1 =>
  obtain ⟨k1, st1, hs1, h2⟩ := h1.head
  generalize hB : ({ st.cur with npw := 1, kd := 0, params := st.cur.params ++ [.nt], nni := st.cur.nni + 1 } : DefR) = Bc
  have hBp : Bc.params = [.nt] := by rw [← hB, hcur]; rfl
  have hBk : Bc.kd = 0 := by rw [← hB]
  have hBn : Bc.npw = 1 := by rw [← hB]
  have hBm : Bc.name = name := by rw [← hB, hcur]; rfl
  have hs1' : stepF .stateTy { st with toks := .k 17 :: r, ty := some (trRes t0), cur := Bc } = some (k1, st1) := by rw [← hB]; exact hs1
  have h1' : StarN (m1 + 1) (.stateTy :: ks, { st with toks := .k 17 :: r, ty := some (trRes t0), cur := Bc }) ([], fin) :=
    .step (stepS_some.mpr ⟨k1, st1, hs1', rfl⟩) h2
  -- the types
  obtain ⟨ts0, res, r1, n2, hn2, hlt1, htl, htsn, hres, hone, hlen1, h3, hTA⟩ := states_spec _ h1' rfl hnn0 (by simp [hBp])
  simp only at hlt1 htl hone hlen1 h3 hTA
  have hTA' : Star (k1 ++ ks, st1) (.armsStart :: ks, { st with toks := r1, ty := some (trRes res), cur := (ts0.map trRes).foldl stF Bc }) := by
    cases hTA with
    | step hs hr => obtain ⟨_, _, e1, rfl⟩ := stepS_some.mp hs; rw [hs1'] at e1; cases e1; exact hr
  have Tp2 := (hT0.trans (Star.one (fs := ks) hs1)).trans hTA'
  have hpA : ∀ f, 2 * st.toks.length + 3 ≤ f → pArrows f st.toks = some (ts0 ++ [res], r1) := by
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [pArrows_tail, hp0 g (by omega)]
    exact htl g (by simp at hlt0 ⊢; omega)
  rw [hBk] at hone
  rcases hone with ⟨h0, _⟩ | ⟨_, ta, tb, rfl, hts1⟩
  · exact absurd rfl h0
  have hls0 : ∀ t ∈ ta ++ .sh .nt :: tb, t ≠ .sh .ls := fun t ht => pArrows_noLs _ _ _ _ (hpA _ (Nat.le_refl _)) t (List.mem_append_left _ ht)
  rw [fold_one hts1, hBp] at hlen1 h3 Tp2
  generalize hj : ta.length = j at hlen1 h3 Tp2
  generalize hts0 : ta ++ tb = ts at hts1 hlen1 h3 Tp2
  have hts : ∀ t ∈ ts, trRes t ≠ .nt ∧ (trRes t).nnt = true := fun t ht => ⟨hts1 t ht, by
    rw [← hts0] at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact htsn t (by simp [ht])
    · exact htsn t (by simp [ht])⟩
  have hls : ∀ t ∈ ts, t ≠ .sh .ls := fun t ht => by
    rw [← hts0] at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hls0 t (by simp [ht])
    · exact hls0 t (by simp [ht])
  have hjl : j ≤ ts.length := by rw [← hts0, ← hj]; simp
  have hne : ts ≠ [] := by
    intro e; subst e
    simp [hBp] at hlen1
  have hfi : (ta ++ .sh .nt :: tb).findIdx isNt = j := by
    rw [findIdx_isNt (fun u hu => hts1 u (by rw [← hts0]; simp [hu])), hj]
  have hei : (ta ++ .sh .nt :: tb).eraseIdx j = ts := by
    rw [List.eraseIdx_append_of_length_le (by omega), hj, Nat.sub_self]; simp [hts0]
  obtain ⟨hfp, hfn, hfname, hfres, hfloop⟩ := fold_stAdd ts hls Bc
  have hu0 : hasLs (Bc.params.map some) = false := by rw [hBp]; rfl
  rw [hu0] at hfp hfn
  rw [hBp] at hfp; rw [hBn] at hfn; rw [hBm] at hfname
  have hP : ((ts.map trRes).foldl stAdd Bc).params = .nt :: (stateKinds false ts).map psCode := by rw [hfp]; rfl
  -- armsStart
  match n2, h3 with
  | 0, h3 => exact absurd h3.zero_nil.1 (by simp)
  | m2 + 1, h3 =>
  obtain ⟨k3, st3, hs3, h4⟩ := h3.head
  obtain ⟨hty, r2, hr1, rfl, rfl⟩ := armsStart_inv hs3
  have Tp3 := Tp2.trans (Star.one (fs := ks) hs3)
  simp only at hty hr1
  simp only [List.cons_append, List.nil_append] at h4 Tp3
  -- the zero arm's binders
  have hcodes : (stateKinds false ts).map psCode = ts.map trRes := sk_codes false ts
  have hfuel := sk_nofuel false ts
  have hinp : ∀ (i : Nat) (h : i < (stateKinds false ts).length),
      ((stateKinds false ts)[i] = .inp ↔ FirstLs ((stateKinds false ts).map psCode) i) := by
    intro i h; rw [hcodes, stateKinds_inp ts hls false i h]; simp
  have hpsl : 0 < (stateKinds false ts).length := by
    rw [stateKinds_length]; exact List.length_pos_iff.mpr hne
  have hjp : j ≤ (stateKinds false ts).length := by rw [stateKinds_length]; exact hjl
  have hk1 : [Sh.nt].length + j = j + 1 := by simp; omega
  obtain ⟨z0, rz, z1, r3, envZ, n4, sl, hn4, hpatZ0, hpatZ, henvZ, hndZ, hlt3, h5, hTZ⟩ :=
    (fun a b => armZ_run hfuel hinp a b hjp (by rfl) (by rfl) h4) hP hk1
  simp only [armK, List.cons_append, List.nil_append] at hpatZ0 hpatZ henvZ hlt3 h5 hTZ
  have Tp4 := Tp3.trans hTZ
  have hK0 : ({ (List.map trRes ts).foldl stAdd Bc with kd := [Sh.nt].length + j } : DefR).kd = j + 1 := hk1
  generalize hC : ({ (List.map trRes ts).foldl stAdd Bc with kd := [Sh.nt].length + j } : DefR) = C at h5 Tp4 hK0
  replace hP : C.params = .nt :: (stateKinds false ts).map psCode := by rw [← hC]; exact hP
  replace hfn : C.npw = 1 + ((stateKinds false ts).map Ps.width).sum := by rw [← hC]; exact hfn
  replace hfname : C.name = name := by rw [← hC]; exact hfname
  obtain ⟨S3, hb3, hd3, hc3, ha3, ht3, hn3, hv3, ho3, hal3, h5, Tp4⟩ : ∃ S3 : St, S3.binds = envZ.map toBd ∧ S3.defs = st.defs ∧
      S3.cur = { C with res := some (trRes res) } ∧ S3.arm = false ∧ S3.toks = r3 ∧ S3.nx = C.npw ∧ S3.vals = [] ∧
      S3.out = st.out ∧ S3.all = st.all ∧ StarN n4 (.expr 0 0 :: .zeroDone :: ks, S3) ([], fin) ∧
      Star (.tyAtom :: .afterColon :: ks, st) (.expr 0 0 :: .zeroDone :: ks, S3) :=
    ⟨{ st with toks := r3, nx := C.npw, binds := envZ.map toBd, cur := { C with res := some (trRes res) }, ty := some (trRes res), sslot := sl }, rfl, rfl, rfl, harm, rfl, rfl, hv, rfl, rfl, by subst hC; exact h5, by subst hC; exact Tp4⟩
  -- the zero arm's context
  have hpsP : ∀ p ∈ stateKinds false ts, p ≠ .fuel ∧ psCode p ≠ .nt ∧ (psCode p).nnt = true := by
    intro p hp
    have hm : psCode p ∈ ts.map trRes := by rw [← hcodes]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨t, ht', e⟩ := List.mem_map.mp hm
    exact ⟨hfuel p hp, by rw [← e]; exact (hts t ht').1, by rw [← e]; exact (hts t ht').2⟩
  have hZe : ∀ e ∈ envZ, e.2.2 ≠ .fuel ∧ psCode e.2.2 ≠ .nt := fun e he =>
    let h := hpsP _ (mkEnv_mem _ _ _ _ henvZ e he).1; ⟨h.1, h.2.1⟩
  have hc0 : CxRel S3 { defs := defs, env := envZ.reverse, self := none } := by
    refine cxRel_arm hD hd3 (fun x bd hx => ?_) (fun x bd hx => ?_) (fun x => ?_) (fun _ _ h => by cases h) (fun h => ?_)
    · rw [hb3] at hx; exact (toBd_typed (pre := []) (by simp) (by simpa using hx)).1
    · rw [hb3] at hx; exact (toBd_typed (pre := []) (by simp) (by simpa using hx)).2
    · rw [hb3]; exact env_toBd envZ hZe x
    · rw [ha3] at h; cases h
  have hrows3 : rows S3 = st.defs ++ [{ C with res := some (trRes res) }] := by simp [rows, hd3, hc3]
  have hnn3 : CxNN S3 := by
    refine ⟨fun bd hbd => ?_, fun d hd => ?_⟩
    · rw [hb3] at hbd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hbd
      obtain ⟨_, _, h3⟩ := hpsP _ (mkEnv_mem _ _ _ _ henvZ e he).1
      exact ⟨_, rfl, h3⟩
    · rw [hrows3] at hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hnn d hd
      · simp at hd; subst hd
        refine ⟨⟨_, rfl, hres⟩, fun p hp => ?_⟩
        simp only [hP, List.mem_cons] at hp
        rcases hp with rfl | hp
        · rfl
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact (hpsP q hq).2.2
  obtain ⟨z, S4, n5, hn5, hpo4, hlt4, h6, _, hsh4, hsp4, hTE0⟩ := expr_star (by decide) h5 hc0 hnn3
  have Tp5 := Tp4.trans hTE0
  -- zeroDone
  match n5, h6 with
  | 0, h6 => exact absurd h6.zero_nil.1 (by simp)
  | m5 + 1, h6 =>
  obtain ⟨k6, S5, hs6, h7⟩ := h6.head
  obtain ⟨z', rest, r5, hv4, hz, ht4, rfl, rfl⟩ := zeroDone_inv hs6
  have Tp6 := Tp5.trans (Star.one (fs := ks) hs6)
  rw [hpo4.vals, hv3] at hv4; injection hv4 with e1 e2; subst e1 e2
  simp only [List.cons_append, List.nil_append] at h7
  have hcur4 : S4.cur = { C with res := some (trRes res) } := by rw [hpo4.cur, hc3]
  -- the step arm's binders
  obtain ⟨s0, nb, rs, s1, r6, envA, envB, n7, sl2, hn7, hpatS0, hpatS, henvS, hndS, hlt6, h8, hTS⟩ :=
    (fun a b => armS_run hfuel hinp a b hjp (by rfl) (by rfl) h7) (by simp only; rw [hcur4]; exact hP) (by simp only; rw [hcur4]; exact hK0)
  simp only [armK, List.cons_append, List.nil_append] at hpatS0 hpatS henvS hlt6 h8 hTS Tp6
  have Tp7 := Tp6.trans hTS
  obtain ⟨S6, hb6, hd6, hc6, ha6, ht6, hn6, hv6, ho6, hal6, h8, Tp7⟩ : ∃ S6 : St, S6.binds = envA.map toBd ++ nbBd nb :: envB.map toBd ∧ S6.defs = st.defs ∧
      S6.cur = { C with res := some (trRes res) } ∧ S6.arm = true ∧ S6.toks = r6 ∧ S6.nx = S4.nx ∧ S6.vals = [z] ∧
      S6.out = st.out ∧ S6.all = st.all ∧ StarN n7 (.expr 0 1 :: .mkLoop :: .defEnd :: ks, S6) ([], fin) ∧
      Star (.tyAtom :: .afterColon :: ks, st) (.expr 0 1 :: .mkLoop :: .defEnd :: ks, S6) :=
    ⟨{ S4 with toks := r6, binds := envA.map toBd ++ nbBd nb :: envB.map toBd, arm := true, sslot := sl2 }, rfl, by rw [hpo4.defs, hd3], hcur4, rfl, rfl, rfl, by simp [hpo4.vals, hv3], by simp [hpo4.out, ho3], by simp [hpo4.all, hal3], h8, by simpa using Tp7⟩
  -- the step arm's context
  generalize hAB : envA ++ envB = envS at henvS
  have hSe : ∀ e ∈ envS, e.2.2 ≠ .fuel ∧ psCode e.2.2 ≠ .nt := fun e he =>
    let h := hpsP _ (mkEnv_mem _ _ _ _ henvS e he).1; ⟨h.1, h.2.1⟩
  have hSn : ∀ e ∈ envS, e.1 ≠ nb := by
    intro e he heq
    have := (mkEnv_mem _ _ _ _ henvS e he).2
    rw [heq] at this; exact (List.nodup_cons.mp hndS).1 this
  have hname : C.name = name := hfname
  have hfr6 : ∀ x, findB (envA.map toBd ++ nbBd nb :: envB.map toBd) x = findB (nbBd nb :: (envA ++ envB).map toBd) x := fun x => by
    rw [findB_front (findB_toBd_none fun e he => hSn e (by rw [← hAB]; exact List.mem_append_left _ he)), ← List.map_append]
  have hc1 : CxRel S6 { defs := defs, env := (nb, 0, .fuel) :: envS.reverse, self := some (name, stateKinds false ts), sres := trRes res, sj := j } := by
    refine cxRel_arm hD hd6 (fun x bd hx => ?_) (fun x bd hx => ?_) (fun x => ?_) (fun sn sps h => ?_) (fun _ => ?_)
    · rw [hb6, hfr6, hAB] at hx; exact (toBd_typed (pre := [nbBd nb]) (by simp [nbBd]) (by simpa using hx)).1
    · rw [hb6, hfr6, hAB] at hx; exact (toBd_typed (pre := [nbBd nb]) (by simp [nbBd]) (by simpa using hx)).2
    · rw [hb6, ← hAB]; exact env_stepA nb envA envB (by rw [hAB]; exact hSe) (by rw [hAB]; exact hSn) x
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hfresh
    · refine ⟨stateKinds false ts, by rw [hc6]; simp [hname], fun e => by rw [e] at hpsl; simp at hpsl, ?_, ?_,
        sk_nont false ts (fun t ht => (hts t ht).1), ?_, by rw [hc6]; exact hK0, hjp⟩
      · rw [hc6]; simp [hP]
      · intro i hi; rw [hc6]; simp only [hP, List.tail_cons]; exact hinp i hi
      · rw [hc6]
  have hrows6 : rows S6 = rows S3 := by simp [rows, hd6, hc6, hd3, hc3]
  have hnn6 : CxNN S6 := by
    refine ⟨fun bd hbd => ?_, fun d hd => by rw [hrows6] at hd; exact hnn3.2 d hd⟩
    rw [hb6] at hbd
    have hbd : bd = nbBd nb ∨ bd ∈ envS.map toBd := by
      rw [← hAB]; simp only [List.map_append, List.mem_append, List.mem_cons] at hbd ⊢
      rcases hbd with h | h | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    rcases hbd with rfl | hbd
    · exact ⟨.nt, rfl, rfl⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hbd
      obtain ⟨_, _, h3⟩ := hpsP _ (mkEnv_mem _ _ _ _ henvS e he).1
      exact ⟨_, rfl, h3⟩
  obtain ⟨s', S7, n8, hn8, hpo7, hlt7, h9, _, hsh7, hsp7, hTE1⟩ := expr_star (by decide) h8 hc1 hnn6
  have Tp8 := Tp7.trans hTE1
  -- mkLoop
  match n8, h9 with
  | 0, h9 => exact absurd h9.zero_nil.1 (by simp)
  | m8 + 1, h9 =>
  obtain ⟨k10, S8, hs10, h10⟩ := h9.head
  obtain ⟨s'', z'', rest', hv7, hs7sh, rfl, rfl⟩ := mkLoop_inv hs10
  have Tp9 := Tp8.trans (Star.one (fs := .defEnd :: ks) hs10)
  rw [hpo7.vals, hv6] at hv7; injection hv7 with e1 e2; injection e2 with e3 e4; subst e1 e3 e4
  simp only [List.nil_append] at h10
  have hcur7 : S7.cur = { C with res := some (trRes res) } := by rw [hpo7.cur, hc6]
  have hl6 : r6.length < r5.length := hlt6
  have ht4' : S4.toks.length = r5.length + 1 := by rw [ht4]; simp
  have ht3' : S4.toks.length < r3.length := by rw [← ht3]; exact hlt4
  have hr1l : r1.length = r2.length + 1 := by rw [hr1]; simp
  have hrl : r.length + 1 < st.toks.length := by simpa using hlt0
  simp only [List.length_cons] at hlt1
  refine ⟨_, _, m8, by omega, h10, by simpa using Tp9, rfl, by simp [hpo7.defs, hd6], by simp [hpo7.out, ho6], by simp [hpo7.all, hal6],
    by simp [hcur7, hname], by simp [hcur7, hK0], ?_, fun hvt hcap1 hcap2 => ?_⟩
  · have := hlt7; simp only [ht6] at this; simp; omega
  -- the spec side
  have hvt' : VT (rows S3) (RN.mk 10 0 0 S7.cur.res false [z, s']) := by
    have e : rows S3 = S7.defs ++ [S7.cur] := by simp [rows, hpo7.defs, hpo7.cur, hd6, hc6, hd3, hc3]
    rw [e]; simpa [rows] using hvt
  have hnoi := nodeOK_noInp (by decide) hvt'.self
  have hzi : z.isInp = false := hnoi z (by simp)
  have hsi : s'.isInp = false := hnoi s' (by simp)
  obtain ⟨tz, htz, _, _, hpz⟩ := hsp4 (hvt'.kid (by simp))
  obtain ⟨tsx, htsx, _, _, hps⟩ := hsp7 (by rw [hrows6]; exact hvt'.kid (by simp))
  have hzs : z.sh = some (trRes res) := by rw [hz, hcur4]
  have hss : s'.sh = some (trRes res) := by rw [hs7sh, hcur7]
  refine ⟨{ name, params := .fuel :: stateKinds false ts, res := trRes res, resLst := false, npw := 1 + ((stateKinds false ts).map Ps.width).foldl (· + ·) 0, cj := j }, rfl, ?_, ?_, ?_, ?_, ?_, ⟨by simp [hcur7, hK0], rfl⟩, ?_, fun f hf => ?_⟩
  · simp [hcur7, hP, psCode]
  · simp [hcur7]
  · simp [hcur7, hfn, foldl_add_eq_sum]
  · intro i hi
    simp only [hcur7, hP]
    cases i with
    | zero => simp [FirstLs]
    | succ i =>
      rw [firstLs_cons_succ]
      simp only [List.getElem_cons_succ]
      rw [hinp i (by simpa using hi)]; simp
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · exact sk_nont false ts (fun t ht => (hts t ht).1) p hp
  · refine ⟨hres, fun q hq => ?_⟩
    simp only [hcur7, hP, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rfl
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hq; exact (hpsP p' hp').2.2
  · have hA := hpA f (by omega)
    have hZ := hpz f (by rw [ht3]; omega) (by simp [Gd])
    rw [ht3, hn3] at hZ
    have hno7 : opNext S7.toks = false := by simpa using defEnd_opNext h10
    have hS := hps f (by rw [ht6]; omega) (fun ⟨_, h, _⟩ => by rw [hno7] at h; cases h)
    rw [ht6, hn6] at hS
    have hlp : isLoop f (.k 8 :: st.toks) = true := by simp only [isLoop, hA, hr1]
    have hjr : ¬ (ta ++ .sh .nt :: tb).length ≤ j := by rw [← hj]; simp
    simp only [pDef, hfresh, Option.isSome_none, Bool.false_eq_true, ite_false, hlp, hA, Option.bind_some, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.length_reverse]
    simp only [← List.reverse_cons, ← List.reverse_append, List.append_assoc, List.singleton_append, List.reverse_reverse, List.length_reverse, hfi, hjr, ite_false, hei]
    have hN1 : (trRes res).hasN = false := Sh.hasN_of_nnt hres (fun e => hty (by rw [e]))
    have hN2 : ∀ p ∈ stateKinds false ts, (match p with | Ps.sh s => s.hasN | _ => false) = false := by
      intro p hp
      have := hpsP p hp
      cases p with
      | sh s' => exact Sh.hasN_of_nnt this.2.2 this.2.1
      | _ => rfl
    have hnpw : C.npw = 1 + List.foldl (fun x1 x2 => x1 + x2) 0 (List.map Ps.width (stateKinds false ts)) := by
      rw [hfn, foldl_add_eq_sum]
    rw [hnpw] at hZ
    simp only [tlS_not_one (by omega : (0 : Nat) ≠ 1)] at hZ
    simp only [tlS, hno7, show ((1 : Nat) == 1) = true from rfl, Bool.not_false, Bool.and_self] at hS
    have hedZ : (z0 ++ z1).eraseDups.length = (z0 ++ z1).length := by rw [eraseDups_of_nodup hndZ]
    have hedS : (nb :: (s0 ++ s1)).eraseDups.length = (s0 ++ s1).length + 1 := by rw [eraseDups_of_nodup hndS]; rfl
    have htz0 : tyOk (trRes res) tz = true := tyOk_of htz ((nobot f).1 _ _ _ _ hZ) hzi hzs
    obtain ⟨xj, hxj⟩ := join_s_of htsx hsi hss
    simp only [hr1, hpatZ0, hpatZ, Option.bind_some, hedZ, bne_self_eq_false, henvZ, hZ, htz0, Bool.not_true, ht4, hpatS0, hpatS, hedS,
      henvS, hS, hxj, Bool.false_eq_true, ite_false]
    split
    · rename_i hcond
      exfalso
      rw [hN1, Bool.false_or, List.any_eq_true] at hcond
      obtain ⟨p, hp, hpt⟩ := hcond
      have := hpsP p hp
      cases p with
      | sh s' =>
        have e : s'.hasN = false := Sh.hasN_of_nnt this.2.2 this.2.1
        simp only at hpt; rw [e] at hpt; cases hpt
      | _ => simp at hpt
    · rw [hcur7, loopNode_toNd hzi hsi]
      have hw20 : (trRes res).width < 2 ^ 20 := by have := hcap2; rw [hcur7] at this; simpa [cw] using this
      have hn20 : S7.nx < 2 ^ 20 := by simpa using hcap1
      simp only [hnpw, show ¬ (2 ^ 20 ≤ S7.nx ∨ 2 ^ 20 ≤ (trRes res).width) by omega, ite_false]

end ParRun
