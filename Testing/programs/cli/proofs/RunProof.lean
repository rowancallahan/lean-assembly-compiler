-- uses: ExecProof Files Args
/-! ### Rules, lines, files -/
/-- the numbers of the rule k -/
theorem RulesIn.get {names h T} : ∀ {rs : List Rule} {l : Buf} {k : Nat} {r}, RulesIn names h T rs l → rs[k]? = some r → RuleIs names h T (l.getD (4 * k) 0) (l.getD (4 * k + 1) 0) (l.getD (4 * k + 2) 0) (l.getD (4 * k + 3) 0) r
  | r :: rs, l, 0, r', ⟨c, a, b, d, l', e, p, q⟩, hr => by cases hr; subst e; exact p
  | r :: rs, l, k + 1, r', ⟨c, a, b, d, l', e, p, q⟩, hr => by
    have := q.get (k := k) (by simpa using hr)
    subst e; rw [show 4 * (k + 1) = 4 * k + 4 by omega]; exact this
/-- the table of rules of the context -/
structure Rules' (c : Ctx) (rs : List Rule) (l : Buf) : Prop where
  table : RulesIn c.names c.c c.t rs l
  few : l.length ≤ 2000004
  count : c.r = rs.length
theorem Rules'.size {c rs l} (R : Rules' c rs l) : (bsize l).toNat = 4 * rs.length := by have := R.few; rw [size_at _ (by omega), R.table.length]
theorem Rules'.at {c rs l k r} {j : UInt64} (R : Rules' c rs l) (hj : j.toNat = 4 * k) (h : rs[k]? = some r) : RuleIs c.names c.c c.t (bget l j) (bget l (j + 1)) (bget l (j + 2)) (bget l (j + 3)) r := by
  have hk := (List.getElem?_eq_some_iff.1 h).1
  have := R.table.length; have := R.few
  obtain ⟨j1, j2, j3⟩ := add3 (t := j) (by omega)
  unfold bget; rw [j1, j2, j3, hj]; exact R.table.get h
theorem steps40 : (1099511627776 : Nat) = maxSteps := by decide
def isBegin' : When → UInt64 | .begin => 1 | .ends => 2 | _ => 3
theorem kind_eq {c rs l k r} {j : UInt64} (R : Rules' c rs l) (hj : j.toNat = 4 * k) (h : rs[k]? = some r) : (bget l j == 1) = isBegin r.when' ∧ (bget l j == 2) = isEnd r.when' := by
  have p := (R.at hj h).2
  cases hw : r.when' <;> rw [hw] at p
  · rw [show _ = _ from p]; decide
  · rw [show _ = _ from p]; decide
  · rw [show _ = _ from p]; decide
  · rw [p.1]; exact ⟨rfl, rfl⟩
  · rw [p.1]; exact ⟨rfl, rfl⟩
theorem Why.ne {r : Ans} {q} (h : Why r q) : r.e ≠ 0 := by intro e; cases q <;> simp only [Why, e] at h <;> first | exact absurd h (by decide) | exact absurd h.1 (by decide) | exact h.elim
/-- a statement, then the rest, but not after `exit` -/
theorem Sim.flow {c u F R} {m : Except Reason (Flow × Awk)} {g : Flow → Awk → Except Reason (Flow × Awk)} (p : Sim c u m (fun _ k _ _ f => k = f.code)) (hR : ∀ s a b, R s 4 a b Flow.exit) (q : ∀ f st, f ≠ .exit → u.k = f.code → State c u.s st → Sim c F (g f st) R) :
    Sim c (if u.e != 0 || u.k == 4 then u else F) (m.bind fun (f, st) => match f with | .exit => .ok (.exit, st) | f => g f st) R := by
  by_cases e0 : u.e = 0
  · rcases p with z | z | z
    · rw [e0] at z; cases z
    · rw [e0] at z; cases z
    cases m with
    | error q => exact absurd e0 z.ne
    | ok y =>
      obtain ⟨f, st1⟩ := y; dsimp only at z
      rw [e0, z.2.2]
      cases f with
      | exit => rw [if_pos (by decide)]; exact .inr (.inr ⟨e0, z.2.1, by rw [z.2.2]; exact hR _ _ _⟩)
      | _ => rw [if_neg (by decide)]; exact q _ _ (by intro h; cases h) z.2.2 z.2.1
  · rw [if_pos (by simp [e0])]
    rcases p with z | z | z
    · exact .inl z
    · exact .inr (.inl z)
    · cases m with
      | error q => exact .inr (.inr z)
      | ok y => exact absurd z.1 e0
theorem flag_same (L : List Nat) (k : Nat) (ends : Bool) : (if ends then L.filter (· ≠ k) else if L.contains k then L else k :: L).contains k = !ends := by
  cases ends with
  | true => simp
  | false => by_cases q : k ∈ L <;> simp [q]
theorem flag_other (L : List Nat) (k j : Nat) (ends : Bool) (h : j ≠ k) : (if ends then L.filter (· ≠ k) else if L.contains k then L else k :: L).contains j = L.contains j := by
  cases ends with
  | true => simp [h]
  | false => by_cases q : k ∈ L <;> simp [q, h]
theorem next4 {j : UInt64} {k : Nat} (h : j.toNat = 4 * k) (q : k < 2 ^ 40) : (j + 4).toNat = 4 * (k + 1) := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega), h]; rfl
section
variable {c : Ctx} {rs : List Rule} {l : Buf} (R : Rules' c rs l)
include R
theorem few_rules : rs.length ≤ 500001 := by have := R.table.length; have := R.few; omega
/-- the BEGIN or the END rules -/
theorem blockLoop_eq (which : When → Bool) (w : UInt64) (hw : ∀ (k : Nat) (j : UInt64) r, j.toNat = 4 * k → rs[k]? = some r → (bget l j == w) = which r.when') (more : List Rule) :
    ∀ (n k : Nat) (j : UInt64) (s : Mem) (st : Awk), rs.drop k = more → j.toNat = 4 * k → k ≤ rs.length → more.length < n → State c s st → Sim c (blockLoop n w j c.t l s) (runBlocks maxSteps which more st) (fun _ k _ _ f => k = f.code) := by
  have few := few_rules R
  induction more with
  | nil =>
    intro n k j s st hd hj hk hn S; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have := List.drop_eq_nil_iff.1 hd
    rw [blockLoop, if_pos (by rw [Bool.not_eq_true', decide_eq_false_iff_not, lt64, R.size]; omega)]; exact Sim.ok rfl S rfl
  | cons r more ih =>
    intro n k j s st hd hj hk hn S; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hr : rs[k]? = some r := by rw [← List.head?_drop, hd]; rfl
    have kl := (List.getElem?_eq_some_iff.1 hr).1
    have hd' : rs.drop (k + 1) = more := by rw [← List.tail_drop, hd]; rfl
    have go := fun s st S => ih n (k + 1) (j + 4) s st hd' (next4 hj (by omega)) (by omega) (by simpa using hn) S
    have ru := R.at hj hr
    rw [blockLoop, if_neg (by rw [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not, lt64, R.size]; omega), bne, hw k j r hj hr]
    cases q : which r.when' with
    | false =>
      have : runBlocks maxSteps which (r :: more) st = runBlocks maxSteps which more st := by generalize maxSteps = N; rw [runBlocks, q]; rfl
      rw [if_pos (by decide), this]; exact go s st S
    | true =>
      have : runBlocks maxSteps which (r :: more) st = (exec maxSteps r.act st).bind fun (f, st) => (match f with | .exit => pure .exit | _ => runBlocks maxSteps which more : M Flow) st := by generalize maxSteps = N; rw [runBlocks, q]; rfl
      have e2 : runBlocks maxSteps which (r :: more) st = (exec maxSteps r.act st).bind fun (f, st) => match f with | .exit => .ok (.exit, st) | f => runBlocks maxSteps which more st := by
        rw [this]; generalize maxSteps = N; congr 1; funext p; obtain ⟨f, st⟩ := p; cases f <;> rfl
      rw [if_neg (by decide), e2, steps40]
      exact ((evals c maxSteps).stmt _ _ _ _ S ru.1).flow (fun _ _ _ => rfl) fun f st1 _ _ S1 => go _ _ S1
omit R in
/-- only the cells of the ranges change -/
theorem Tab.flags {s s' st st'} (l : Laid c s) (T : Tab c s st) (g : Grow s s') (h : ∀ k, k < 12 + 3 * c.names.length ∨ 12 + 3 * c.names.length + c.r ≤ k → s'.at k = s.at k) (ha : st'.arrays = st.arrays := by rfl) (hv : st'.vars = st.vars := by rfl) : Tab c s' st' := by
  have fd := c.f_eq
  have n12 : 12 ≤ c.names.length := (l.name (i := 0) (x := txt "NF") (by rw [l.names12 (by decide)]; decide)).2.1
  refine ⟨fun i x i0 hx => ?_, fun i x i0 hx => ?_, fun i x i0 i12 hx => ?_, by rw [ha]; exact T.nf, by rw [h _ (by omega)]; exact T.start, by rw [h _ (by omega)]; exact T.deep, ?_⟩
  · have := l.below hx; rw [ha, hv, h _ (by omega)]; exact T.kinds i x i0 hx
  · have := l.below hx; rw [h _ (by omega), h _ (by omega), h _ (by omega)]
    intro z; obtain ⟨a, b⟩ := T.arr i x i0 hx z; exact ⟨g.keep.str a (.inl (b.below l)), b.grow g⟩
  · rw [hv]; exact T.own i x i0 i12 hx
  · obtain ⟨E, t1, t2, t3⟩ := T.elems
    exact ⟨E, ⟨by rw [h _ (by omega)]; exact t1.count, fun j e hj => (t1.elems j e hj).keep l g fun k h1 _ => h k (by omega), t1.uniq⟩, fun i x i0 hx => by rw [ha]; exact t2 i x i0 hx, t3⟩
/-- whether a rule with a range has begun -/
theorem State.flag {s st k} {i : UInt64} (S : State c s st) (hk : k < rs.length) (hi : i.toNat = 12 + 3 * c.names.length + k) (ends : Bool) :
    State c (setCell s i (1 - if ends then 1 else 0)) { st with open' := if ends then st.open'.filter (· ≠ k) else if st.open'.contains k then st.open' else k :: st.open' } := by
  have L := S.laid
  have vl := L.vsize; have cr := R.count
  have A : ∀ j, (setCell s i (1 - if ends then 1 else 0)).at j = if i.toNat = j then (1 - if ends then 1 else 0) else s.at j := fun j => by rw [setCell, at_set _ _ _ _ _ _ (by omega)]
  generalize hs2 : setCell s i (1 - if ends then 1 else 0) = s2 at A
  have hh : s2.h = s.h := by subst hs2; rfl
  have low : ∀ j, j < 12 + 3 * c.names.length → s2.at j = s.at j := fun j hj => by rw [A, if_neg (by omega)]
  have p2 : s2.p = s.p := by unfold Mem.p; rw [low 0 (by omega)]
  have g : Grow s s2 := ⟨by rw [hh]; exact Keep.refl _ _ _, ⟨low 1 (by omega), low 7 (by omega), low 8 (by omega)⟩, by rw [p2]; exact Nat.le_refl _⟩
  have n12 : 12 ≤ c.names.length := (L.name (i := 0) (x := txt "NF") (by rw [L.names12 (by decide)]; decide)).2.1
  refine ⟨⟨by rw [hh]; exact L.hsize, by subst hs2; in_front L.cached, by subst hs2; rw [setCell, bset_len]; exact L.few, L.named, by rw [low 7 (by omega)]; exact L.low, by rw [low 8 (by omega)]; exact L.mid, by rw [g.lo, p2, low 1 (by omega), low 8 (by omega)]; exact L.half,
    by rw [low 10 (by omega)]; exact L.flags, by rw [hh]; exact L.consts, by rw [low 12 (by omega)]; exact L.zero⟩,
    fun j z j0 hz => ?_, S.arrays.flags L g (fun k hk => by rw [A, if_neg (by omega)]), by rw [low 2 (by omega), low 3 (by omega), p2, g.lo]; exact S.count, fun j z hz => ?_, ?_, by subst hs2; exact S.out, by rw [low 6 (by omega)]; exact S.status, fun j hj => ?_⟩
  · have := (L.name hz).1
    rw [low _ (by omega), low _ (by omega), low _ (by omega)]; exact (S.vars j z j0 hz).imp id fun V => V.grow L g
  · rw [hh, low 3 (by omega)]; exact (S.fields j z hz).grow L g
  · obtain ⟨w, h1, h2, h3⟩ := S.line; rw [hh, low 4 (by omega), low 5 (by omega), low 11 (by omega)]; exact ⟨w, h1, h2, h3.grow g⟩
  · rw [A]
    by_cases q : j = k
    · subst q; rw [if_pos hi]; dsimp only; rw [flag_same]; cases ends <;> rfl
    · rw [if_neg (by omega), S.open' j hj]; dsimp only; rw [flag_other _ _ _ _ q]
omit R in
theorem app_low {j t s} (h : bget l j < 3) : applies1 j t l s = ok3 s 2 0 0 := by rw [applies1, if_pos h]
/-- the tests of `applies1` for a kind that is known -/
macro "kinds" h:ident : tactic => `(tactic| (rw [applies1]; dsimp only; rw [$h:ident]; simp only [show ¬ (3 : UInt64) < 3 by decide, show ¬ (4 : UInt64) < 3 by decide, show ¬ (5 : UInt64) < 3 by decide,
  show ((3 : UInt64) == 3) = true from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((5 : UInt64) == 4) = false from rfl,
  show ((4 : UInt64) == 5) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, Bool.false_and, Bool.true_and, Bool.true_or, Bool.false_or, Bool.false_eq_true, if_false, if_true]))
omit R in
theorem app_all {j t s} (h : bget l j = 3) : applies1 j t l s = ok3 s 2 1 0 := by kinds h
omit R in
theorem app_expr {j t s} (h : bget l j = 4) : applies1 j t l s = let r := evalR 1099511627776 0 (bget l (j + 1)) t s; if r.e != 0 then r else ok3 r.s 2 (isTrue1 r.s.h r.k r.a r.b) 0 := by kinds h
/-- the end of a range is looked for -/
def ends1 (j : UInt64) (t l : Buf) (i : UInt64) (s : Mem) : Ans := let r := evalR 1099511627776 0 (bget l (j + 2)) t s; if r.e != 0 then r else ok3 (setCell r.s i (1 - isTrue1 r.s.h r.k r.a r.b)) 2 1 0
omit R in
theorem app_in {j t s} (h : bget l j = 5) (f : bget s.v (bget s.v 10 + j / 4) = 1) : applies1 j t l s = ends1 j t l (bget s.v 10 + j / 4) s := by
  kinds h; rw [f]
  simp only [show ((1 : UInt64) == 1) = true from rfl, if_true, show ((ok3 s 2 1 0).e != 0) = false from rfl, Bool.false_eq_true, if_false, show (ok3 s 2 1 0).s = s from rfl, show isTrue1 s.h (ok3 s 2 1 0).k (ok3 s 2 1 0).a (ok3 s 2 1 0).b = 1 from rfl, show ((1 : UInt64) != 1) = false from rfl, ends1]
omit R in
theorem app_out {j t s} (h : bget l j = 5) (f : bget s.v (bget s.v 10 + j / 4) = 0) : applies1 j t l s = let r := evalR 1099511627776 0 (bget l (j + 1)) t s; if r.e != 0 then r else
    if isTrue1 r.s.h r.k r.a r.b != 1 then ok3 r.s 2 (isTrue1 r.s.h r.k r.a r.b) 0 else ends1 j t l (bget s.v 10 + j / 4) r.s := by
  kinds h; rw [f]; simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false, ends1]
/-- does the rule k run? -/
theorem applies_eq {s st k r} {j : UInt64} (S : State c s st) (hj : j.toNat = 4 * k) (h : rs[k]? = some r) :
    Sim c (applies1 j c.t l s) (applies maxSteps k r.when' st) (fun _ _ a _ b => a = if b then 1 else 0) := by
  have few := few_rules R
  have kl := (List.getElem?_eq_some_iff.1 h).1
  have ru := (R.at hj h).2
  have L := S.laid
  cases hw : r.when' <;> rw [hw] at ru
  · rw [app_low (by rw [show bget l j = 1 from ru]; decide)]; exact Sim.ok (x := false) rfl S rfl
  · rw [app_low (by rw [show bget l j = 2 from ru]; decide)]; exact Sim.ok (x := false) rfl S rfl
  · rw [app_all ru]; exact Sim.ok (x := true) rfl S rfl
  · next e =>
    have : applies maxSteps k (.expr e) st = (eval maxSteps e st).bind fun (v, st) => .ok (v.isTrue, st) := by generalize maxSteps = N; rw [applies]; rfl
    rw [app_expr ru.1, this, steps40]; dsimp only
    refine Sim.step ((evals c maxSteps).val _ _ _ _ S ru.2) fun v st1 _ _ S1 ⟨g1, V⟩ => ?_
    rw [isTrue1_eq S1.laid V]; exact Sim.ok rfl S1 rfl
  · next x y =>
    have i1 : (bget s.v 10 + j / 4).toNat = 12 + 3 * c.names.length + k := by
      have := L.vsize; have := L.few
      rw [bget_at' s 10 10 rfl, add_nat _ _ (by rw [L.flags, UInt64.toNat_div, hj]; simp only [UInt64.reduceToNat]; omega), L.flags, UInt64.toNat_div, hj]; simp only [UInt64.reduceToNat]; omega
    have fl := S.open' k (by rw [R.count]; exact kl)
    have fl' : bget s.v (bget s.v 10 + j / 4) = _ := (bget_at' s _ _ i1).trans fl
    -- the second value, when the rule is inside its range
    have second : ∀ {s1 st1}, State c s1 st1 → Sim c (ends1 j c.t l (bget s.v 10 + j / 4) s1)
        ((eval maxSteps y st1).bind fun (v, st) => .ok (true, { st with open' := if v.isTrue then st.open'.filter (· ≠ k) else if st.open'.contains k then st.open' else k :: st.open' })) (fun _ _ a _ b => a = if b then 1 else 0) := by
      intro s1 st1 S1; rw [ends1, steps40]; dsimp only
      refine Sim.step ((evals c maxSteps).val _ _ _ _ S1 ru.2.2) fun v st2 _ _ S2 ⟨g2, V⟩ => ?_
      rw [isTrue1_eq S2.laid V]
      exact Sim.ok rfl (S2.flag R kl i1 v.isTrue) rfl
    by_cases ins : st.open'.contains k = true
    · have : applies maxSteps k (.range x y) st = (eval maxSteps y st).bind fun (v, st) => .ok (true, { st with open' := if v.isTrue then st.open'.filter (· ≠ k) else if st.open'.contains k then st.open' else k :: st.open' }) := by
        generalize maxSteps = N; rw [applies]; show ((if st.open'.contains k then pure true else _ : M Bool) st).bind _ = _; rw [if_pos ins]; rfl
      rw [if_pos ins] at fl'
      rw [app_in ru.1 fl', this]; exact second S
    · have : applies maxSteps k (.range x y) st = (eval maxSteps x st).bind fun (u, st) => if u.isTrue then (eval maxSteps y st).bind fun (v, st) => .ok (true, { st with open' := if v.isTrue then st.open'.filter (· ≠ k) else if st.open'.contains k then st.open' else k :: st.open' }) else .ok (false, st) := by
        generalize maxSteps = N; rw [applies]; show ((if st.open'.contains k then pure true else (do return (← eval N x).isTrue) : M Bool) st).bind _ = _; rw [if_neg ins]
        show ((eval N x st).bind _).bind _ = _
        cases eval N x st with
        | error => rfl
        | ok p =>
          obtain ⟨u, st⟩ := p; show (if u.isTrue then _ else _ : M Bool) st = if u.isTrue then _ else _
          cases u.isTrue
          · rw [if_neg (by decide), if_neg (by decide)]; rfl
          · rw [if_pos rfl, if_pos rfl]; rfl
      rw [if_neg ins] at fl'
      rw [app_out ru.1 fl', this, steps40]; dsimp only
      refine Sim.step ((evals c maxSteps).val _ _ _ _ S ru.2.1) fun u st1 _ _ S1 ⟨g1, V⟩ => ?_
      rw [isTrue1_eq S1.laid V]; dsimp only
      cases hu : u.isTrue with
      | false => rw [if_pos (by decide), if_neg (by decide)]; exact Sim.ok (x := false) rfl S1 rfl
      | true => rw [if_neg (by decide), if_pos rfl]; exact second S1
/-- the rules for one line -/
theorem ruleLoop_eq (more : List Rule) : ∀ (n k : Nat) (j : UInt64) (s : Mem) (st : Awk), rs.drop k = more → j.toNat = 4 * k → k ≤ rs.length → more.length < n → State c s st →
    Sim c (ruleLoop n j c.t l s) (runLine' maxSteps k more st) (fun _ k _ _ f => k = f.code) := by
  have few := few_rules R
  induction more with
  | nil =>
    intro n k j s st hd hj hk hn S; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have := List.drop_eq_nil_iff.1 hd
    rw [ruleLoop, if_pos (by rw [Bool.not_eq_true', decide_eq_false_iff_not, lt64, R.size]; omega)]; exact Sim.ok rfl S rfl
  | cons r more ih =>
    intro n k j s st hd hj hk hn S; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hr : rs[k]? = some r := by rw [← List.head?_drop, hd]; rfl
    have kl := (List.getElem?_eq_some_iff.1 hr).1
    have hd' : rs.drop (k + 1) = more := by rw [← List.tail_drop, hd]; rfl
    have go := fun s st S => ih n (k + 1) (j + 4) s st hd' (next4 hj (by omega)) (by omega) (by simpa using hn) S
    have ru := R.at hj hr
    rw [ruleLoop, if_neg (by rw [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not, lt64, R.size]; omega)]; dsimp only
    have : runLine' maxSteps k (r :: more) st = (applies maxSteps k r.when' st).bind fun (b, st) => if b then (exec maxSteps r.act st).bind fun (f, st) => match f with | .exit => .ok (.exit, st) | f => (match f with | .next => pure .on | _ => runLine' maxSteps (k + 1) more : M Flow) st else runLine' maxSteps (k + 1) more st := by
      generalize maxSteps = N; rw [runLine']; show (applies N k r.when' st).bind _ = _; congr 1; funext p; obtain ⟨b, st⟩ := p; dsimp only
      cases b
      · rfl
      · show (exec N r.act st).bind _ = _; congr 1; funext p; obtain ⟨f, st⟩ := p; cases f <;> rfl
    rw [this]
    refine Sim.step (applies_eq R S hj hr) fun b st1 _ _ S1 ha => ?_
    rw [ha]; dsimp only
    cases b with
    | false => rw [if_pos (by decide), if_neg (by decide)]; exact go _ _ S1
    | true =>
      rw [if_neg (by decide), if_pos rfl, steps40]
      refine ((evals c maxSteps).stmt _ _ _ _ S1 ru.1).flow (fun _ _ _ => rfl) fun f st2 ne kf S2 => ?_
      rw [kf]
      cases f with
      | next => rw [if_pos (by decide)]; exact Sim.ok rfl S2 rfl
      | exit => exact absurd rfl ne
      | _ => rw [if_neg (by decide)]; exact go _ _ S2
end
