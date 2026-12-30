-- uses: EvalSteps
/-! ### `evalR` is `eval` and `exec` -/
def Flow.code : Flow → UInt64
  | .on => 0
  | .brk => 1
  | .cont => 2
  | .next => 3
  | .exit => 4
/-- with n steps the program and the specification do the same -/
structure Evals (c : Ctx) (n : Nat) : Prop where
  val : ∀ e k s st, State c s st → IsE c.names c.c c.t e k → Sim c (evalR n 0 k c.t s) (eval n e st) (Gives s)
  num : ∀ e k s st, State c s st → IsE c.names c.c c.t e k → Sim c (evalR n 1 k c.t s) (numOf n e st) (GivesN s)
  text : ∀ e k s st, State c s st → IsE c.names c.c c.t e k → Sim c (evalR n 2 k c.t s) (textAt n e st) (GivesT s)
  list : ∀ l k s st, State c s st → IsL c.names c.c c.t l k → Sim c (evalR n 3 k c.t s) (evalAll n l st) (fun s' _ a _ l => Grow s s' ∧ Wait s' l a)
  left : ∀ e k s st, State c s st → IsE c.names c.c c.t e k → Sim c (evalR n 4 k c.t s) (leftOf n e st) (fun s' k a b l => Grow s s' ∧ IsLeft c s' k a b l)
  pat : ∀ e k s st, State c s st → IsE c.names c.c c.t e k → Sim c (evalR n 6 k c.t s) (patAt' n e st) (fun s' _ a b o => ∃ w, o = awkPattern w ∧ Grow s s' ∧ Str s'.h a b w ∧ Live s' a b)
  stmt : ∀ x k s st, State c s st → IsS c.names c.c c.t x k → Sim c (evalR n 5 k c.t s) (exec n x st) (fun _ k _ _ f => k = f.code)
  block : ∀ l k s st, State c s st → IsB c.names c.c c.t l k → Sim c (evalR n 5 k c.t s) (exec n (.block l) st) (fun _ k _ _ f => k = f.code)
  round : ∀ ks x b k s st i j d, State (c.inner ks) s st → (∀ e ∈ c.hid, e.own ≤ 2 ^ 32 + c.dep) → Node c.t k 44 i j d → c.names[i.toNat]? = some x → IsS c.names c.c c.t b d → Sim c (evalR n 7 k c.t s) (rounds n x b ks st) (fun _ k _ _ f => k = f.code)
theorem truth_eq {s k a b x} {c : Ctx} (L : Laid c s) (V : IsV s k a b x) : IsV s 2 (isTrue1 s.h k a b) 0 (truth x.isTrue) := by rw [isTrue1_eq L V]; exact ⟨rfl, truth_num _⟩
theorem not_eq {s k a b x} {c : Ctx} (L : Laid c s) (V : IsV s k a b x) : IsV s 2 (1 - isTrue1 s.h k a b) 0 (truth !x.isTrue) := by
  rw [isTrue1_eq L V]; cases x.isTrue <;> exact ⟨rfl, by decide, by decide⟩
theorem quot_eq {a x b y} (h : IsNum a x) (h' : IsNum b y) : IsNum (signed (if isNeg a == isNeg b then 0 else 1) (size53 a / size53 b)) (x.tdiv y) := by
  have p := size_eq h; have q := size_eq h'
  have hq : (size53 a / size53 b).toNat = x.natAbs / y.natAbs := by rw [UInt64.toNat_div, p, q]
  have le : x.natAbs / y.natAbs ≤ 2 ^ 53 := Nat.le_trans (Nat.div_le_self _ _) h.1
  have sgn : ∀ m : Int, m.natAbs = x.natAbs / y.natAbs → m ≤ 0 ∨ ¬ (decide (x < 0) != decide (y < 0)) → 0 ≤ m ∨ (decide (x < 0) != decide (y < 0)) → IsNum (signed (if (decide (x < 0) != decide (y < 0)) then 1 else 0) (size53 a / size53 b)) m := by
    intro m hm s1 s2
    cases z : (decide (x < 0) != decide (y < 0)) <;> rw [z] at s1 s2 <;> simp at s1 s2
    · rw [signed, if_neg (by decide)]; exact ⟨by omega, by omega⟩
    · rw [signed, if_pos (by decide)]; exact ⟨by omega, by rw [neg_nat, hq]; omega⟩
  rw [signs_eq h h']
  have ta : (x.tdiv y).natAbs = x.natAbs / y.natAbs := Int.natAbs_tdiv x y
  refine sgn _ ta ?_ ?_
  · by_cases x0 : x < 0 <;> by_cases y0 : y < 0 <;> simp [x0, y0]
    · have := Int.tdiv_nonneg (a := -x) (b := y) (by omega) (by omega); rw [Int.neg_tdiv] at this; omega
    · exact Int.tdiv_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  · by_cases x0 : x < 0 <;> by_cases y0 : y < 0 <;> simp [x0, y0]
    · exact Int.tdiv_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.tdiv_nonneg (by omega) (by omega)
theorem not_quot {names h T e k} (he : IsE names h T e k) (q : ∀ a b, e ≠ .calc' .div a b) : (bget T k == 13 && bget T (k + 3) == 3) = false := by
  rw [Bool.eq_false_iff]; intro z; simp only [Bool.and_eq_true, beq_iff_eq] at z
  have no : ∀ c : UInt64, c ≠ 13 → bget T k ≠ c := fun c h e => h (e.symm.trans z.1)
  cases e with
  | calc' o a b =>
    rw [IsE] at he; obtain ⟨_, _, nd2, _⟩ := he; have := nd2.2.2.2.2.symm.trans z.2
    cases o with
    | div => exact q _ _ rfl
    | _ => exact absurd this (by decide)
  | ere => rw [IsE] at he; obtain ⟨_, _, _, _, nd, _⟩ := he; exact no 18 (by decide) nd.2.1
  | index => rw [IsE] at he; obtain ⟨_, _, _, nd, _⟩ := he; exact no 22 (by decide) nd.2.1
  | isIn => rw [IsE] at he; obtain ⟨_, _, _, nd, _⟩ := he; exact no 23 (by decide) nd.2.1
  | fits => rw [IsE] at he; obtain ⟨_, _, nd, _⟩ := he; exact no 19 (by decide) nd.2.1
  | cmp => rw [IsE] at he; obtain ⟨_, _, nd, _⟩ := he; exact no 11 (by decide) nd.2.1
  | assign => rw [IsE] at he; obtain ⟨_, _, nd, _⟩ := he; exact no 5 (by decide) nd.2.1
  | incr => rw [IsE] at he; obtain ⟨_, _, nd, _⟩ := he; exact no 6 (by decide) nd.2.1
  | num => rw [IsE] at he; obtain ⟨_, _, _, nd, _⟩ := he; exact no 1 (by decide) nd.2.1
  | str => rw [IsE] at he; obtain ⟨_, _, _, nd, _⟩ := he; exact no 2 (by decide) nd.2.1
  | name => rw [IsE] at he; obtain ⟨_, _, _, nd, _⟩ := he; exact no 3 (by decide) nd.2.1
  | field => rw [IsE] at he; obtain ⟨_, _, _, nd, _⟩ := he; exact no 4 (by decide) nd.2.1
  | cond => rw [IsE] at he; obtain ⟨_, _, _, nd, _⟩ := he; exact no 7 (by decide) nd.2.1
  | or => rw [IsE] at he; obtain ⟨_, _, _, nd, _⟩ := he; exact no 8 (by decide) nd.2.1
  | and => rw [IsE] at he; obtain ⟨_, _, _, nd, _⟩ := he; exact no 9 (by decide) nd.2.1
  | not => rw [IsE] at he; obtain ⟨_, _, _, nd, _⟩ := he; exact no 10 (by decide) nd.2.1
  | cat => rw [IsE] at he; obtain ⟨_, _, _, nd, _⟩ := he; exact no 12 (by decide) nd.2.1
  | neg => rw [IsE] at he; obtain ⟨_, _, _, nd, _⟩ := he; exact no 14 (by decide) nd.2.1
  | pos => rw [IsE] at he; obtain ⟨_, _, _, nd, _⟩ := he; exact no 15 (by decide) nd.2.1
  | paren => rw [IsE] at he; obtain ⟨_, _, _, nd, _⟩ := he; exact no 16 (by decide) nd.2.1
  | call => rw [IsE] at he; obtain ⟨_, _, _, nd, _⟩ := he; exact no 17 (by decide) nd.2.1
theorem not_ere {names h T e k} (he : IsE names h T e k) (q : ∀ p, e ≠ .ere p) : bget T k ≠ 18 := by
  intro z
  have no : ∀ c : UInt64, c ≠ 18 → bget T k ≠ c := fun c h e => h (e.symm.trans z)
  cases e <;> rw [IsE] at he
  case ere p => exact q p rfl
  all_goals first
    | (obtain ⟨_, _, _, nd, _⟩ := he; exact absurd (nd.2.1.symm.trans z) (by decide))
    | (obtain ⟨_, _, nd, _⟩ := he; exact absurd (nd.2.1.symm.trans z) (by decide))
section
variable {c : Ctx} {n : Nat} (E : Evals c n)
include E
omit E in
theorem evalAll_one {n e l st xs st'} (h : evalAll n (e :: l) st = .ok (xs, st')) : ∃ y ys, xs = y :: ys := by
  cases n with
  | zero => rw [evalAll] at h; cases h
  | succ n =>
    have : evalAll (n + 1) (e :: l) st = (eval n e st).bind fun (x, st) => (evalAll n l st).bind fun (xs, st) => .ok (x :: xs, st) := by rw [evalAll]; rfl
    rw [this] at h
    cases h1 : eval n e st with
    | error => rw [h1] at h; cases h
    | ok p =>
      rw [h1] at h; obtain ⟨x, st1⟩ := p
      have h : (evalAll n l st1).bind (fun (xs, st) => .ok (x :: xs, st)) = .ok (xs, st') := h
      cases h2 : evalAll n l st1 with
      | error => rw [h2] at h; cases h
      | ok p => rw [h2] at h; cases h; exact ⟨_, _, rfl⟩
theorem val_step (e k s st) (S : State c s st) (h : IsE c.names c.c c.t e k) (hf : ∀ f l, e ≠ .call f l) : Sim c (evalR (n + 1) 0 k c.t s) (eval (n + 1) e st) (Gives s) := by
  have L := S.laid
  cases e <;> rw [IsE] at h
  case num m =>
    obtain ⟨a, b, d, nd, hm⟩ := h
    rw [ev_num _ _ _ _ nd.2.1, nd.2.2.1, eval]; exact Sim.ok rfl S ⟨Grow.refl _, rfl, hm⟩
  case str w =>
    obtain ⟨a, b, d, nd, hw⟩ := h
    rw [ev_str _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1, eval]; exact Sim.ok rfl S ⟨Grow.refl _, rfl, L.str hw⟩
  case ere p =>
    obtain ⟨a, b, d, w, nd, hw, hp⟩ := h
    obtain ⟨t2, l2⟩ := L.str hw
    obtain ⟨u, e, h1, h2⟩ := S.line
    rw [ev_ere _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1, bget_at' s 4 4 rfl, bget_at' s 5 5 rfl]
    have q := fitsR_eq S false h1 h2 t2 l2
    rw [needed_eq, hp] at q
    have : eval (n + 1) (.ere p) st = .ok (truth ((firstMatch p u 0).isSome != false), st) := by rw [eval, Bool.bne_false, ← e.text]; rfl
    rw [this]; exact q
  case index x i =>
    have h' : IsE c.names c.c c.t (.index x i) k := by rw [IsE]; exact h
    obtain ⟨a, b, d, nd, _⟩ := h
    rw [ev_elem _ _ _ _ nd.2.1, eval]; dsimp only
    refine Sim.step (E.left _ _ _ _ S h') fun l st1 _ _ S1 ⟨g1, hl⟩ => ?_
    exact (getL_eq S1 hl).mono fun x ⟨g2, V⟩ => ⟨g1.trans g2, V⟩
  case isIn i x =>
    obtain ⟨a, b, d, nd, hx, hl, ne⟩ := h
    obtain ⟨e, es, rfl⟩ : ∃ e l, i = e :: l := by cases i with | nil => exact absurd rfl ne | cons e l => exact ⟨e, l, rfl⟩
    rw [ev_isIn _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1, eval]; dsimp only
    refine Sim.step (E.list _ _ _ _ S hl) fun l st1 e1 _ S1 ⟨g1, W⟩ => ?_
    obtain ⟨y, ys, rfl⟩ := evalAll_one e1
    exact (inR_eq S1 (by simp) W hx).mono fun x ⟨g2, V⟩ => ⟨g1.trans g2, V⟩
  case fits no x p =>
    obtain ⟨i, j, nd, hx, hp⟩ := h
    rw [ev_fits _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1, nd.2.2.2.2, eval]; dsimp only
    refine Sim.step (E.text _ _ _ _ S hx) fun v st1 _ _ S1 ⟨g1, _, V, l1⟩ => ?_
    refine Sim.step (E.pat _ _ _ _ S1 hp) fun o st2 _ _ S2 ⟨w, e, g2, U, l2⟩ => ?_
    subst e
    exact (fitsR_eq S2 no (g2.keep.str V (.inl (l1.below S1.laid))) (l1.grow g2) U l2).mono fun x ⟨g3, V⟩ => ⟨(g1.trans g2).trans g3, V⟩
  case call f l => exact absurd rfl (hf f l)
  case name x =>
    have h' : IsE c.names c.c c.t (.name x) k := by rw [IsE]; exact h
    obtain ⟨a, b, d, nd, _⟩ := h
    rw [ev_name _ _ _ _ nd.2.1, eval]; dsimp only
    refine Sim.step (E.left _ _ _ _ S h') fun l st1 _ _ S1 ⟨g1, hl⟩ => ?_
    exact (getL_eq S1 hl).mono fun x ⟨g2, V⟩ => ⟨g1.trans g2, V⟩
  case field x =>
    have h' : IsE c.names c.c c.t (.field x) k := by rw [IsE]; exact h
    obtain ⟨a, b, d, nd, _⟩ := h
    rw [ev_field _ _ _ _ nd.2.1, eval]; dsimp only
    refine Sim.step (E.left _ _ _ _ S h') fun l st1 _ _ S1 ⟨g1, hl⟩ => ?_
    exact (getL_eq S1 hl).mono fun x ⟨g2, V⟩ => ⟨g1.trans g2, V⟩
  case paren x =>
    obtain ⟨a, b, d, nd, hx⟩ := h
    rw [ev_paren _ _ _ _ nd.2.1, nd.2.2.1, eval]; exact E.val _ _ _ _ S hx
  case assign o x e =>
    obtain ⟨a, b, nd, hx, he⟩ := h
    cases o with
    | none =>
      rw [ev_set _ _ _ _ nd.2.1 nd.2.2.2.2, nd.2.2.1, nd.2.2.2.1, eval]; dsimp only
      refine Sim.step (E.left _ _ _ _ S hx) fun l st1 _ _ S1 ⟨g1, hl⟩ => ?_
      refine Sim.step (E.val _ _ _ _ S1 he) fun y st2 _ _ S2 ⟨g2, V⟩ => ?_
      exact (storeR_eq S2 (hl.grow S1 g2) V).mono fun x ⟨g3, V⟩ => ⟨(g1.trans g2).trans g3, V⟩
    | some o =>
      have z : bget c.t (k + 3) = o.code + 1 := nd.2.2.2.2
      rw [ev_assign _ _ _ _ nd.2.1 (by rw [z]; cases o <;> decide), nd.2.2.1, nd.2.2.2.1, z, show o.code + 1 - 1 = o.code by simp, eval]; dsimp only
      refine Sim.step (E.left _ _ _ _ S hx) fun l st1 _ _ S1 ⟨g1, hl⟩ => ?_
      refine Sim.step (E.num _ _ _ _ S1 he) fun y st2 _ _ S2 ⟨g2, _, V⟩ => ?_
      have p := (assignR_eq (o := o) S2 (hl.grow S1 g2) V).mono (R' := Gives s) fun x ⟨g3, V⟩ => ⟨(g1.trans g2).trans g3, V⟩
      refine Eq.mp ?_ p; congr 1
      show ((l.get st2).bind _).bind _ = (l.get st2).bind _
      cases l.get st2 <;> rfl
  case incr pre d x =>
    obtain ⟨a, z, nd, hx, hz⟩ := h
    rw [ev_incr _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1, nd.2.2.2.2, eval]; dsimp only
    refine Sim.step (E.left _ _ _ _ S hx) fun l st1 _ _ S1 ⟨g1, hl⟩ => ?_
    have p := (incrR_eq S1 hl pre hz).mono (R' := Gives s) fun x ⟨g3, V⟩ => ⟨g1.trans g3, V⟩
    refine Eq.mp ?_ p; congr 1
    show ((l.get st1).bind _).bind _ = (l.get st1).bind _
    cases l.get st1 <;> rfl
  case cond x y z =>
    obtain ⟨i, j, m, nd, hx, hy, hz⟩ := h
    rw [ev_cond _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1, nd.2.2.2.2, eval]; dsimp only
    refine Sim.step (E.val _ _ _ _ S hx) fun v st1 _ _ S1 ⟨g1, V⟩ => ?_
    rw [isTrue1_eq S1.laid V]
    cases hv : v.isTrue with
    | true => rw [if_pos (by decide)]; dsimp only; rw [hv]; exact (E.val _ _ _ _ S1 hy).mono fun x ⟨g2, V⟩ => ⟨g1.trans g2, V⟩
    | false => rw [if_neg (by decide)]; dsimp only; rw [hv]; exact (E.val _ _ _ _ S1 hz).mono fun x ⟨g2, V⟩ => ⟨g1.trans g2, V⟩
  case or x y =>
    obtain ⟨i, j, m, nd, hx, hy⟩ := h
    rw [ev_or _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1, eval]; dsimp only
    refine Sim.step (E.val _ _ _ _ S hx) fun v st1 _ _ S1 ⟨g1, V⟩ => ?_
    have T := truth_eq S1.laid V
    rw [isTrue1_eq S1.laid V] at T ⊢
    cases hv : v.isTrue with
    | true => rw [if_pos (by decide)]; dsimp only; rw [hv] at T ⊢; exact Sim.ok rfl S1 ⟨g1, T⟩
    | false =>
      rw [if_neg (by decide)]; dsimp only; rw [hv]
      refine Sim.step (E.val _ _ _ _ S1 hy) fun v st2 _ _ S2 ⟨g2, V⟩ => ?_
      exact Sim.ok rfl S2 ⟨g1.trans g2, truth_eq S2.laid V⟩
  case and x y =>
    obtain ⟨i, j, m, nd, hx, hy⟩ := h
    rw [ev_and _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1, eval]; dsimp only
    refine Sim.step (E.val _ _ _ _ S hx) fun v st1 _ _ S1 ⟨g1, V⟩ => ?_
    have T := truth_eq S1.laid V
    rw [isTrue1_eq S1.laid V] at T ⊢
    cases hv : v.isTrue with
    | false => rw [if_neg (by decide)]; dsimp only; rw [hv] at T ⊢; exact Sim.ok rfl S1 ⟨g1, T⟩
    | true =>
      rw [if_pos (by decide)]; dsimp only; rw [hv]
      refine Sim.step (E.val _ _ _ _ S1 hy) fun v st2 _ _ S2 ⟨g2, V⟩ => ?_
      exact Sim.ok rfl S2 ⟨g1.trans g2, truth_eq S2.laid V⟩
  case not x =>
    obtain ⟨i, j, m, nd, hx⟩ := h
    rw [ev_not _ _ _ _ nd.2.1, nd.2.2.1, eval]; dsimp only
    refine Sim.step (E.val _ _ _ _ S hx) fun v st1 _ _ S1 ⟨g1, V⟩ => ?_
    exact Sim.ok rfl S1 ⟨g1, not_eq S1.laid V⟩
  case cmp o x y =>
    obtain ⟨i, j, nd, hx, hy⟩ := h
    rw [ev_cmp _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1, nd.2.2.2.2, eval]; dsimp only
    refine Sim.step (E.val _ _ _ _ S hx) fun v st1 _ _ S1 ⟨g1, V⟩ => ?_
    refine Sim.step (E.val _ _ _ _ S1 hy) fun u st2 _ _ S2 ⟨g2, U⟩ => ?_
    exact (compareR_eq S2 o (V.grow S1.laid g2) U).mono fun x ⟨g3, V⟩ => ⟨(g1.trans g2).trans g3, V⟩
  case cat x y =>
    obtain ⟨i, j, m, nd, hx, hy⟩ := h
    rw [ev_cat _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1, eval]; dsimp only
    refine Sim.step (E.text _ _ _ _ S hx) fun v st1 _ _ S1 ⟨g1, _, V, l1⟩ => ?_
    refine Sim.step (E.text _ _ _ _ S1 hy) fun u st2 _ _ S2 ⟨g2, _, U, l2⟩ => ?_
    have p := catR_eq S2 (g2.keep.str V (.inl (l1.below S1.laid))) (l1.grow g2) U l2
    rcases p with p | p | ⟨p1, p2, g3, p3, p4, p5⟩
    · exact .inl p
    · exact .inr (.inl p)
    · exact .inr (.inr ⟨p1, p2, (g1.trans g2).trans g3, p3, p4, p5⟩)
  case calc' o x y =>
    obtain ⟨i, j, nd, hx, hy⟩ := h
    rw [ev_calc _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1, nd.2.2.2.2, eval]; dsimp only
    refine Sim.step (E.num _ _ _ _ S hx) fun v st1 _ _ S1 ⟨g1, _, V⟩ => ?_
    refine Sim.step (E.num _ _ _ _ S1 hy) fun u st2 _ _ S2 ⟨g2, _, U⟩ => ?_
    have p := calcR_eq S2 o V U
    show Sim c _ ((lift (compute o v u) st2).bind _) _
    cases hc : lift (compute o v u) st2 with
    | error => rw [hc] at p; exact p
    | ok r =>
      rw [hc] at p
      rcases p with p | p | ⟨p1, p2, g3, p3⟩
      · exact .inl p
      · exact .inr (.inl p)
      · exact .inr (.inr ⟨p1, p2, (g1.trans g2).trans g3, p3⟩)
  case neg x =>
    obtain ⟨i, j, m, nd, hx⟩ := h
    rw [ev_neg _ _ _ _ nd.2.1, nd.2.2.1, eval]; dsimp only
    refine Sim.step (E.num _ _ _ _ S hx) fun v st1 _ _ S1 ⟨g1, _, V⟩ => ?_
    exact Sim.ok rfl S1 ⟨g1, rfl, neg_num V⟩
  case pos x =>
    obtain ⟨i, j, m, nd, hx⟩ := h
    rw [ev_pos _ _ _ _ nd.2.1, nd.2.2.1, eval]
    have p := E.num _ _ _ _ S hx
    show Sim c _ ((numOf n x st).bind _) _
    cases hc : numOf n x st with
    | error => rw [hc] at p; exact p
    | ok r =>
      rw [hc] at p
      rcases p with p | p | ⟨p1, p2, g3, p3⟩
      · exact .inl p
      · exact .inr (.inl p)
      · exact .inr (.inr ⟨p1, p2, g3, p3⟩)
theorem call_step (f l k s st) (S : State c s st) (h : IsE c.names c.c c.t (.call f l) k) : Sim c (evalR (n + 1) 0 k c.t s) (eval (n + 1) (.call f l) st) (Gives s) := by
  have L := S.laid
  rw [IsE] at h
  obtain ⟨i, y, d, nd, hf, hi, ar, hl⟩ := h
  have hy : bget c.t (k + 2) = y := nd.2.2.2.1
  have fs : (f = "length" ∧ i = 0) ∨ (f = "substr" ∧ i = 1) ∨ (f = "index" ∧ i = 2) ∨ (f = "tolower" ∧ i = 3) ∨ (f = "toupper" ∧ i = 4) ∨ (f = "int" ∧ i = 5) ∨ (f = "match" ∧ i = 6) ∨ (f = "sub" ∧ i = 7) ∨ (f = "gsub" ∧ i = 8) ∨ (f = "sprintf" ∧ i = 9) ∨ (f = "split" ∧ i = 10) := by
    have e : ∀ j : UInt64, i.toNat = j.toNat → i = j := fun j h => UInt64.toNat_inj.1 h
    rcases (by omega : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 ∨ i.toNat = 7 ∨ i.toNat = 8 ∨ i.toNat = 9 ∨ i.toNat = 10) with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hf <;> cases hf
    · exact .inl ⟨rfl, e 0 h⟩
    · exact .inr (.inl ⟨rfl, e 1 h⟩)
    · exact .inr (.inr (.inl ⟨rfl, e 2 h⟩))
    · exact .inr (.inr (.inr (.inl ⟨rfl, e 3 h⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, e 4 h⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, e 5 h⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, e 6 h⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, e 7 h⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, e 8 h⟩))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, e 9 h⟩)))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, e 10 h⟩)))))))))
  -- the arguments
  have cons : ∀ {e l j}, IsL c.names c.c c.t (e :: l) j → bget c.t j = 20 ∧ IsE c.names c.c c.t e (bget c.t (j + 1)) ∧ IsL c.names c.c c.t l (bget c.t (j + 2)) := by
    intro e l j h; rw [IsL] at h; obtain ⟨a, b, d, nd, _, h1, h2⟩ := h; exact ⟨nd.2.1, by rw [nd.2.2.1]; exact h1, by rw [nd.2.2.2.1]; exact h2⟩
  have nil : ∀ {j}, IsL c.names c.c c.t [] j → bget c.t j = 21 := by intro j h; rw [IsL] at h; obtain ⟨a, b, d, nd⟩ := h; exact nd.2.1
  have n17 := nd.2.1; have nx := nd.2.2.1
  -- sub and gsub
  have put : ∀ (all : Bool) (f : String) (x : UInt64), (x = 7 ∨ x = 8) → x - 7 = (if all then 1 else 0) → bget c.t (k + 1) = x → arity f l.length = (decide (l.length = 2) || decide (l.length = 3)) →
      (∀ p r, eval (n + 1) (.call f [p, r]) st = (patAt' n p st).bind fun (o, st) => (textAt n r st).bind fun (r, st) => replaceIn all o r (.field 0) st) →
      (∀ p r x, eval (n + 1) (.call f [p, r, x]) st = (patAt' n p st).bind fun (o, st) => (textAt n r st).bind fun (r, st) => (leftOf n x st).bind fun (x, st) => replaceIn all o r x st) → arity f l.length = true → Sim c (evalR (n + 1) 0 k c.t s) (eval (n + 1) (.call f l) st) (Gives s) := by
    intro all f x hx x7 nx a1 ev2 ev3 a2
    rw [a1] at a2
    have ri : ∀ (u r : Bytes) (x : Left) (st : Awk), replaceIn all (awkPattern u) r x st = (x.get st).bind fun (y, st) => (needed (awkPattern u) st).bind fun (P, st) => putNew all x P r y.text st := by
      intro u r x st
      show ((x.get st).bind _) = _
      congr 1; funext p; obtain ⟨y, st⟩ := p
      show ((needed (awkPattern u) st).bind _) = _
      congr 1; funext p; obtain ⟨P, st⟩ := p
      show _ = putNew all x P r y.text st; unfold putNew; dsimp only
      generalize replaceFrom P r y.text all (2 * y.text.length + 2) 0 false = o
      by_cases o0 : o.2 ≠ 0
      · rw [if_pos o0, if_pos o0]; rfl
      · rw [if_neg o0, if_neg o0]; rfl
    match l, a2, hl with
    | [p, r], _, hl =>
      obtain ⟨_, hp, hl⟩ := cons hl; obtain ⟨_, hr, hl⟩ := cons hl
      rw [ev_put2 _ _ _ _ x hx n17 nx (by rw [hy]; exact nil hl), hy, ev2, x7]; dsimp only
      refine Sim.step (E.pat _ _ _ _ S hp) fun o st1 _ _ S1 ⟨u, e, g1, t1, l1⟩ => ?_
      refine Sim.step (E.text _ _ _ _ S1 hr) fun w st2 _ _ S2 ⟨g2, _, t2, l2⟩ => ?_
      subst e; dsimp only; rw [ri]
      exact (subR_eq S2 all (x := .field 0) ⟨rfl, by decide, by decide⟩ (g2.keep.str t1 (.inl (l1.below S1.laid))) (l1.grow g2) t2 l2).mono fun x ⟨g3, V⟩ => ⟨(g1.trans g2).trans g3, V⟩
    | [p, r, z], _, hl =>
      obtain ⟨_, hp, hl⟩ := cons hl; obtain ⟨_, hr, hl⟩ := cons hl; obtain ⟨z20, hz, _⟩ := cons hl
      rw [ev_put3 _ _ _ _ x hx n17 nx (by rw [hy, z20]; decide), hy, ev3, x7]; dsimp only
      refine Sim.step (E.pat _ _ _ _ S hp) fun o st1 _ _ S1 ⟨u, e, g1, t1, l1⟩ => ?_
      refine Sim.step (E.text _ _ _ _ S1 hr) fun w st2 _ _ S2 ⟨g2, _, t2, l2⟩ => ?_
      refine Sim.step (E.left _ _ _ _ S2 hz) fun x st3 _ _ S3 ⟨g3, hx⟩ => ?_
      subst e; dsimp only; rw [ri]
      have g23 := g2.trans g3
      exact (subR_eq S3 all hx (g23.keep.str t1 (.inl (l1.below S1.laid))) (l1.grow g23) (g3.keep.str t2 (.inl (l2.below S2.laid))) (l2.grow g3)).mono fun x ⟨g4, V⟩ => ⟨(g1.trans g23).trans g4, V⟩
    | [], a, _ => simp at a
    | [_], a, _ => simp at a
    | _ :: _ :: _ :: _ :: l, a, _ => simp at a
  rcases fs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- length
    match l, ar, hl with
    | [], _, hl =>
      rw [ev_len0 _ _ _ _ n17 nx (by rw [hy]; exact nil hl), bget_at' s 5 5 rfl, bget_at' s 4 4 rfl]
      obtain ⟨w, e, h1, h2⟩ := S.line
      have : eval (n + 1) (.call "length" []) st = .ok (.num st.line.text.length, st) := by rw [eval] <;> rfl
      rw [this, e.text]; exact Sim.ok rfl S ⟨Grow.refl _, rfl, len_num h1 L.short⟩
    | [e], _, hl =>
      obtain ⟨h20, he, _⟩ := cons hl
      by_cases nm : bget c.t (bget c.t (y + 1)) = 3
      · have : ∃ x, e = .name x := by cases e <;> rw [IsE] at he <;> first | exact ⟨_, rfl⟩ | (exfalso; obtain ⟨_, _, _, nd, _⟩ := he; exact absurd (nd.2.1.symm.trans nm) (by decide)) | (exfalso; obtain ⟨_, _, _, _, nd, _⟩ := he; exact absurd (nd.2.1.symm.trans nm) (by decide)) | (exfalso; obtain ⟨_, _, nd, _⟩ := he; exact absurd (nd.2.1.symm.trans nm) (by decide))
        obtain ⟨x, rfl⟩ := this
        rw [IsE] at he; obtain ⟨a, _, _, nd2, hx⟩ := he
        rw [ev_lenV _ _ _ _ n17 nx (by rw [hy]; exact h20) (by rw [hy]; exact nm), hy, nd2.2.2.1]
        have : eval (n + 1) (.call "length" [.name x]) st = match look st.arrays x with | some l => .ok (.num l.length, st) | none => (getVar x st).bind fun (y, st) => .ok (.num y.text.length, st) := by
          rw [eval]; show (match look st.arrays x with | some l => _ | none => _ : M Val) st = _
          cases look st.arrays x <;> rfl
        rw [this]; exact lengthR_eq S hx
      · rw [ev_len _ _ _ _ n17 nx (by rw [hy]; exact h20) (by rw [hy]; exact nm), hy]; dsimp only
        have : eval (n + 1) (.call "length" [e]) st = (textAt n e st).bind fun (w, st) => .ok (.num w.length, st) := by
          rw [eval]
          · rfl
          · rintro x rfl; rw [IsE] at he; obtain ⟨_, _, _, nd2, _⟩ := he; exact nm nd2.2.1
        rw [this]
        refine Sim.step (E.text _ _ _ _ S he) fun w st1 _ _ S1 ⟨g1, _, t1, _⟩ => ?_
        exact Sim.ok rfl S1 ⟨g1, rfl, len_num t1 S1.laid.short⟩
  · -- substr
    match l, ar, hl with
    | [a, m], _, hl =>
      obtain ⟨_, ha, hl⟩ := cons hl; obtain ⟨_, hm, hl⟩ := cons hl
      rw [ev_sub2 _ _ _ _ n17 nx (by rw [hy]; exact nil hl), hy]; dsimp only
      have : eval (n + 1) (.call "substr" [a, m]) st = (textAt n a st).bind fun (w, st) => (numOf n m st).bind fun (i, st) => .ok (.str (w.drop (i.toNat - 1)), st) := by rw [eval] <;> rfl
      rw [this]
      refine Sim.step (E.text _ _ _ _ S ha) fun w st1 _ _ S1 ⟨g1, _, t1, l1⟩ => ?_
      refine Sim.step (E.num _ _ _ _ S1 hm) fun i st2 _ _ S2 ⟨g2, _, hi⟩ => ?_
      obtain ⟨r1, r2⟩ := drop_eq (g2.keep.str t1 (.inl (l1.below S1.laid))) hi
      exact Sim.ok rfl S2 ⟨g1.trans g2, rfl, r1, by have := l1.grow g2; have := r1.le; unfold Live at *; omega⟩
    | [a, m, z], _, hl =>
      obtain ⟨_, ha, hl⟩ := cons hl; obtain ⟨_, hm, hl⟩ := cons hl; obtain ⟨z20, hz, _⟩ := cons hl
      rw [ev_sub3 _ _ _ _ n17 nx (by rw [hy, z20]; decide), hy]; dsimp only
      have : eval (n + 1) (.call "substr" [a, m, z]) st = (textAt n a st).bind fun (w, st) => (numOf n m st).bind fun (i, st) => (numOf n z st).bind fun (j, st) => .ok (.str ((w.drop (i.toNat - 1)).take j.toNat), st) := by rw [eval] <;> rfl
      rw [this]
      refine Sim.step (E.text _ _ _ _ S ha) fun w st1 _ _ S1 ⟨g1, _, t1, l1⟩ => ?_
      refine Sim.step (E.num _ _ _ _ S1 hm) fun i st2 _ _ S2 ⟨g2, _, hi⟩ => ?_
      refine Sim.step (E.num _ _ _ _ S2 hz) fun j st3 _ _ S3 ⟨g3, _, hj⟩ => ?_
      have g23 := g2.trans g3
      obtain ⟨r1, r2⟩ := drop_eq (g23.keep.str t1 (.inl (l1.below S1.laid))) hi
      obtain ⟨r3, r4⟩ := take_eq r1 hj
      exact Sim.ok rfl S3 ⟨g1.trans g23, rfl, r3, by have := l1.grow g23; have := r1.le; have := r3.le; unfold Live at *; omega⟩
    | [], ar, _ => cases ar
    | [_], ar, _ => cases ar
    | _ :: _ :: _ :: _ :: l, ar, _ => simp [arity] at ar
  · -- index
    match l, ar, hl with
    | [a, m], _, hl =>
      obtain ⟨_, ha, hl⟩ := cons hl; obtain ⟨_, hm, hl⟩ := cons hl
      rw [ev_index _ _ _ _ n17 nx, hy]; dsimp only
      have : eval (n + 1) (.call "index" [a, m]) st = (textAt n a st).bind fun (w, st) => (textAt n m st).bind fun (u, st) => .ok (.num (findText u 0 w), st) := by rw [eval] <;> rfl
      rw [this]
      refine Sim.step (E.text _ _ _ _ S ha) fun w st1 _ _ S1 ⟨g1, _, t1, l1⟩ => ?_
      refine Sim.step (E.text _ _ _ _ S1 hm) fun u st2 _ _ S2 ⟨g2, _, t2, l2⟩ => ?_
      have t1' := g2.keep.str t1 (.inl (l1.below S1.laid))
      obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
      have le1 := t1'.le; have hs := S2.laid.hsize
      have r := findAt_eq t2 S2.laid.short w N _ _ 1 0 t1' rfl (by omega) (by omega)
      have b := findText_le u w 0
      rw [hN]; exact Sim.ok rfl S2 ⟨g1.trans g2, rfl, by omega, by omega⟩
    | [], ar, _ => cases ar
    | [_], ar, _ => cases ar
    | _ :: _ :: _ :: l, ar, _ => simp [arity] at ar
  · -- tolower
    match l, ar, hl with
    | [a], _, hl =>
      obtain ⟨_, ha, hl⟩ := cons hl
      rw [ev_low _ _ _ _ n17 nx, hy]; dsimp only
      have : eval (n + 1) (.call "tolower" [a]) st = (textAt n a st).bind fun (w, st) => .ok (.str (w.map lower), st) := by rw [eval] <;> rfl
      rw [this]
      refine Sim.step (E.text _ _ _ _ S ha) fun w st1 _ _ S1 ⟨g1, _, t1, l1⟩ => ?_
      exact (caseR_eq S1 0 lower lower_eq t1 l1).mono fun x ⟨g2, V⟩ => ⟨g1.trans g2, V⟩
    | [], ar, _ => cases ar
    | _ :: _ :: l, ar, _ => simp [arity] at ar
  · -- toupper
    match l, ar, hl with
    | [a], _, hl =>
      obtain ⟨_, ha, hl⟩ := cons hl
      rw [ev_up _ _ _ _ n17 nx, hy]; dsimp only
      have : eval (n + 1) (.call "toupper" [a]) st = (textAt n a st).bind fun (w, st) => .ok (.str (w.map upper), st) := by rw [eval] <;> rfl
      rw [this]
      refine Sim.step (E.text _ _ _ _ S ha) fun w st1 _ _ S1 ⟨g1, _, t1, l1⟩ => ?_
      exact (caseR_eq S1 1 upper upper_eq t1 l1).mono fun x ⟨g2, V⟩ => ⟨g1.trans g2, V⟩
    | [], ar, _ => cases ar
    | _ :: _ :: l, ar, _ => simp [arity] at ar
  · -- int
    match l, ar, hl with
    | [], ar, _ => cases ar
    | _ :: _ :: l, ar, _ => simp [arity] at ar
    | [e], _, hl =>
      obtain ⟨_, he, hl⟩ := cons hl
      by_cases q : ∃ a b, e = .calc' .div a b
      · obtain ⟨a, b, rfl⟩ := q
        rw [IsE] at he; obtain ⟨i, j, nd2, ha, hb⟩ := he
        rw [ev_quot _ _ _ _ n17 nx (by rw [hy]; exact nd2.2.1) (by rw [hy]; exact nd2.2.2.2.2), hy, nd2.2.2.1, nd2.2.2.2.1]; dsimp only
        have : eval (n + 1) (.call "int" [.calc' .div a b]) st = (numOf n a st).bind fun (x, st) => (numOf n b st).bind fun (y, st) => if y = 0 then .error .zero else .ok (.num (x.tdiv y), st) := by
          rw [eval]; show (numOf n a st).bind _ = _; congr 1; funext p; obtain ⟨x, st⟩ := p
          show (numOf n b st).bind _ = _; congr 1; funext p; obtain ⟨y, st⟩ := p
          show (if y = 0 then stop .zero else pure (Val.num (x.tdiv y)) : M Val) st = if y = 0 then _ else _
          split <;> rfl
        rw [this]
        refine Sim.step (E.num _ _ _ _ S ha) fun x st1 _ _ S1 ⟨g1, _, h1⟩ => ?_
        refine Sim.step (E.num _ _ _ _ S1 hb) fun y st2 _ _ S2 ⟨g2, _, h2⟩ => ?_
        generalize (evalR n 1 j c.t (evalR n 1 i c.t s).s).a = v at h2 ⊢
        have v0 : (v == 0) = decide (y = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; obtain ⟨h3, h4⟩ := h2; show _ = 0 ↔ _; omega
        rw [v0]
        by_cases y0 : y = 0
        · rw [if_pos (by simpa using y0)]; exact Sim.wrong (if_pos y0) rfl
        · rw [if_neg (by simpa using y0)]; exact Sim.ok (if_neg y0) S2 ⟨g1.trans g2, rfl, quot_eq h1 h2⟩
      · have nq : (bget c.t (bget c.t (y + 1)) == 13 && bget c.t (bget c.t (y + 1) + 3) == 3) = false := by
          exact not_quot he fun a b z => q ⟨a, b, z⟩
        rw [ev_int _ _ _ _ n17 nx (by rw [hy]; exact nq), hy]; dsimp only
        have : eval (n + 1) (.call "int" [e]) st = (eval n e st).bind fun (x, st) => (lift (x.toNum true) st).bind fun (y, st) => .ok (.num y, st) := by
          rw [eval]
          · rfl
          · rintro a b rfl; exact q ⟨a, b, rfl⟩
        rw [this]
        refine Sim.step (E.val _ _ _ _ S he) fun v st1 _ _ S1 ⟨g1, V⟩ => ?_
        have p : Sim c (asNum _ 1 _ _ _) _ _ := asNum_eq S1 true V
        dsimp only
        cases hc : lift (v.toNum true) st1 with
        | error => rw [hc] at p; exact p
        | ok r =>
          rw [hc] at p
          rcases p with p | p | ⟨p1, p2, g3, p3⟩
          · exact .inl p
          · exact .inr (.inl p)
          · exact .inr (.inr ⟨p1, p2, g1.trans g3, p3⟩)
  · -- match
    match l, ar, hl with
    | [a, m], _, hl =>
      obtain ⟨_, ha, hl⟩ := cons hl; obtain ⟨_, hm, hl⟩ := cons hl
      rw [ev_match _ _ _ _ n17 nx, hy]; dsimp only
      have : eval (n + 1) (.call "match" [a, m]) st = (textAt n a st).bind fun (w, st) => (patAt' n m st).bind fun (o, st) => (needed o st).bind fun (p, st) =>
          let v : Int × Int := match firstMatch p w 0 with | some (i, j) => (i + 1, j - i) | none => (0, -1)
          (setVar (txt "RSTART") (.num v.1) st).bind fun (_, st) => (setVar (txt "RLENGTH") (.num v.2) st).bind fun (_, st) => .ok (.num v.1, st) := by rw [eval] <;> rfl
      rw [this]
      refine Sim.step (E.text _ _ _ _ S ha) fun w st1 _ _ S1 ⟨g1, _, t1, l1⟩ => ?_
      refine Sim.step (E.pat _ _ _ _ S1 hm) fun o st2 _ _ S2 ⟨u, e, g2, t2, l2⟩ => ?_
      subst e
      exact (matchR_eq S2 (g2.keep.str t1 (.inl (l1.below S1.laid))) (l1.grow g2) t2 l2).mono fun x ⟨g3, V⟩ => ⟨(g1.trans g2).trans g3, V⟩
    | [], ar, _ => cases ar
    | [_], ar, _ => cases ar
    | _ :: _ :: _ :: l, ar, _ => simp [arity] at ar
  · exact put false "sub" 7 (.inl rfl) rfl nx rfl (fun p r => by rw [eval] <;> rfl) (fun p r x => by rw [eval] <;> rfl) ar
  · exact put true "gsub" 8 (.inr rfl) rfl nx rfl (fun p r => by rw [eval] <;> rfl) (fun p r x => by rw [eval] <;> rfl) ar
  · -- sprintf
    match l, ar, hl with
    | [], ar, _ => cases ar
    | e :: es, _, hl =>
      rw [ev_form _ _ _ _ n17 nx, hy]; dsimp only
      have : eval (n + 1) (.call "sprintf" (e :: es)) st = (evalAll n (e :: es) st).bind fun (l, st) => (match l with
          | f :: l => (lift (formatted (f.text.length + 1) f.text l) st).bind fun (w, st) => .ok (.str w, st)
          | [] => .error .program) := by
        rw [eval]
        · show (evalAll n (e :: es) st).bind _ = _; congr 1; funext p; obtain ⟨l, st⟩ := p
          cases l with
          | nil => rfl
          | cons f l => rfl
      rw [this]
      refine Sim.step (E.list _ _ _ _ S hl) fun l st1 hx _ S1 ⟨g1, W⟩ => ?_
      obtain ⟨y, ys, rfl⟩ := evalAll_one hx
      dsimp only
      have p := formR_eq S1 y ys _ W
      cases hc : lift (formatted (y.text.length + 1) y.text ys) st1 with
      | error => rw [hc] at p; exact p
      | ok r =>
        rw [hc] at p
        rcases p with p | p | ⟨p1, p2, g3, p3⟩
        · exact .inl p
        · exact .inr (.inl p)
        · exact .inr (.inr ⟨p1, p2, g1.trans g3, p3⟩)
  · -- split
    have num3 : ∀ {e j}, IsE c.names c.c c.t e j → bget c.t j = 3 → ∃ x, e = .name x := by
      intro e j he nm
      cases e <;> rw [IsE] at he <;> first | exact ⟨_, rfl⟩ | (exfalso; obtain ⟨_, _, _, nd, _⟩ := he; exact absurd (nd.2.1.symm.trans nm) (by decide)) | (exfalso; obtain ⟨_, _, _, _, nd, _⟩ := he; exact absurd (nd.2.1.symm.trans nm) (by decide)) | (exfalso; obtain ⟨_, _, nd, _⟩ := he; exact absurd (nd.2.1.symm.trans nm) (by decide))
    obtain ⟨u, z, r, rfl, short⟩ : ∃ u z r, l = u :: z :: r ∧ (r = [] ∨ ∃ p, r = [p]) := by
      match l, ar with
      | [], ar => cases ar
      | [_], ar => cases ar
      | [a, b], _ => exact ⟨a, b, [], rfl, .inl rfl⟩
      | [a, b, c], _ => exact ⟨a, b, [c], rfl, .inr ⟨c, rfl⟩⟩
      | _ :: _ :: _ :: _ :: l, ar => simp [arity] at ar
    obtain ⟨y20, hu, hl⟩ := cons hl; obtain ⟨_, hz, hr⟩ := cons hl
    by_cases nm : bget c.t (bget c.t (bget c.t (y + 2) + 1)) = 3
    rotate_left
    · have m : noName (bget c.t (y + 2)) c.t = 1 := by rw [noName, if_neg (by simpa using nm)]
      rw [ev_splitN _ _ _ _ n17 nx (by rw [hy]; exact y20) (by rw [hy]; exact m)]
      refine Sim.wrong (q := .program) ?_ rfl
      rw [eval]
      · rfl
      all_goals intros; simp_all
      all_goals first | (rw [IsE] at hz; obtain ⟨_, _, _, nd2, _⟩ := hz; exact nm nd2.2.1)
    have m : noName (bget c.t (y + 2)) c.t = 0 := by rw [noName, if_pos (by simpa using nm)]
    obtain ⟨x, rfl⟩ := num3 hz nm
    rw [IsE] at hz; obtain ⟨g, _, _, nd2, hx⟩ := hz
    rcases short with rfl | ⟨p, rfl⟩
    · -- FS separates
      have r21 := nil hr
      rw [ev_splitO _ _ _ _ n17 nx (by rw [hy]; exact m) (by rw [hy, lone, if_pos (by decide)]; dsimp only; rw [r21]; rfl), hy]; dsimp only
      have : eval (n + 1) (.call "split" [u, .name x]) st = (textAt n u st).bind fun (w, st) => (textOf "FS" st).bind fun (f, st) => (lift (splitSep false f w) st).bind fun (l, st) =>
          (setArray x ((List.range l.length).map fun (k : Nat) => (intText (k + 1), .field (l[k]?.getD []))) st).bind fun (_, st) => .ok (.num l.length, st) := by
        rw [eval]
        show (textAt n u st).bind _ = _
        congr 1; funext p; obtain ⟨w, st⟩ := p
        simp only [splitSep_false]
        rfl
      rw [this]
      refine Sim.step (E.text _ _ _ _ S hu) fun w st1 _ _ S1 ⟨g1, _, t1, l1⟩ => ?_
      rw [splitO]; dsimp only; rw [if_pos (by simpa using r21), nd2.2.2.1, splitF]
      have pf := textV_eq (k := 3) (x := "FS") S1 (by rw [S1.laid.names12 (by decide)]; exact ofs_name.2.2.1) ofs_name.2.2.2.1
      refine Sim.step pf fun f st2 _ _ S2 ⟨g2, _, t2, l2⟩ => ?_
      exact (splitA_eq (pat := false) S2 hx (g2.keep.str t1 (.inl (l1.below S1.laid))) (l1.grow g2) t2 l2).mono fun x ⟨g3, V⟩ => ⟨(g1.trans g2).trans g3, V⟩
    obtain ⟨r20, hp, _⟩ := cons hr
    have r21 : (bget c.t (bget c.t (bget c.t (y + 2) + 2)) == 21) = false := by rw [r20]; rfl
    by_cases q : ∃ P, p = .ere P
    · -- a pattern separates
      obtain ⟨P, rfl⟩ := q
      rw [IsE] at hp; obtain ⟨a, b, _, f, nd3, hf, hP⟩ := hp
      rw [ev_splitO _ _ _ _ n17 nx (by rw [hy]; exact m) (by rw [hy, lone, if_pos (by decide)]; dsimp only; rw [nd3.2.1, r21]; rfl), hy]; dsimp only
      have : eval (n + 1) (.call "split" [u, .name x, .ere P]) st = (textAt n u st).bind fun (w, st) => (lift (splitSep true f w) st).bind fun (l, st) =>
          (setArray x ((List.range l.length).map fun (k : Nat) => (intText (k + 1), .field (l[k]?.getD []))) st).bind fun (_, st) => .ok (.num l.length, st) := by
        rw [eval]
        show (textAt n u st).bind _ = _
        congr 1; funext p; obtain ⟨w, st⟩ := p
        have e : splitSep true f w = .ok (if w = [] then [] else splitPat P w (w.length + 2) 0 0) := by rw [splitSep, if_pos (.inl rfl), hP]
        dsimp only; rw [e]; rfl
      rw [this]
      refine Sim.step (E.text _ _ _ _ S hu) fun w st1 _ _ S1 ⟨g1, _, t1, l1⟩ => ?_
      rw [splitO]; dsimp only; rw [if_neg (by rw [r21]; decide), nd2.2.2.1, nd3.2.2.1, nd3.2.2.2.1]
      obtain ⟨t2, l2⟩ := S1.laid.str hf
      exact (splitA_eq (pat := true) S1 hx t1 l1 t2 l2).mono fun x ⟨g3, V⟩ => ⟨g1.trans g3, V⟩
    · -- a value separates
      have q : ∀ P, p ≠ .ere P := fun P h => q ⟨P, h⟩
      have n18 : bget c.t (bget c.t (bget c.t (bget c.t (y + 2) + 2) + 1)) ≠ 18 := not_ere hp q
      rw [ev_split _ _ _ _ n17 nx (by rw [hy]; exact m) (by rw [hy, lone, if_pos (by decide)]; dsimp only; rw [r21, if_neg (by simpa using n18)]), hy]; dsimp only
      have : eval (n + 1) (.call "split" [u, .name x, p]) st = (textAt n u st).bind fun (w, st) => (textAt n p st).bind fun (f, st) => (lift (splitSep false f w) st).bind fun (l, st) =>
          (setArray x ((List.range l.length).map fun (k : Nat) => (intText (k + 1), .field (l[k]?.getD []))) st).bind fun (_, st) => .ok (.num l.length, st) := by
        rw [eval]
        show (textAt n u st).bind _ = _
        congr 1; funext v; obtain ⟨w, st⟩ := v
        simp only [splitSep_false]
        cases p <;> first | exact absurd rfl (q _) | rfl
      rw [this]
      refine Sim.step (E.text _ _ _ _ S hu) fun w st1 _ _ S1 ⟨g1, _, t1, l1⟩ => ?_
      refine Sim.step (E.text _ _ _ _ S1 hp) fun f st2 _ _ S2 ⟨g2, _, t2, l2⟩ => ?_
      rw [nd2.2.2.1]
      exact (splitA_eq (pat := false) S2 hx (g2.keep.str t1 (.inl (l1.below S1.laid))) (l1.grow g2) t2 l2).mono fun x ⟨g3, V⟩ => ⟨(g1.trans g2).trans g3, V⟩
end
