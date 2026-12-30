-- uses: EvalProof
/-! ### Statements, and all steps together -/
theorem discard_run (m : M α) (st : Awk) : (discard m) st = (m st).bind fun (_, st) => .ok ((), st) := by
  simp only [discard, Functor.discard, Functor.mapConst, Functor.map, StateT.map, Function.comp, bind, Except.bind, pure, Except.pure]
theorem discard_then (m : M α) (f : M β) (st : Awk) : (discard m >>= fun _ => f) st = (m st).bind fun (_, st) => f st := by
  show ((discard m) st).bind (fun (_, st) => f st) = _
  rw [discard_run]; cases m st <;> rfl
section
variable {c : Ctx} {n : Nat} (E : Evals c n)
include E
theorem num_step (e k s st) (S : State c s st) (h : IsE c.names c.c c.t e k) : Sim c (evalR (n + 1) 1 k c.t s) (numOf (n + 1) e st) (GivesN s) := by
  have : numOf (n + 1) e st = (eval n e st).bind fun (x, st) => lift (x.toNum false) st := by rw [numOf]; rfl
  rw [ev_asNum, this]; dsimp only
  refine Sim.step (E.val _ _ _ _ S h) fun v st1 _ _ S1 ⟨g1, V⟩ => ?_
  exact (asNum_eq S1 false V : Sim c (asNum _ 0 _ _ _) _ _).mono fun x ⟨g2, r⟩ => ⟨g1.trans g2, r⟩
theorem text_step (e k s st) (S : State c s st) (h : IsE c.names c.c c.t e k) : Sim c (evalR (n + 1) 2 k c.t s) (textAt (n + 1) e st) (GivesT s) := by
  have : textAt (n + 1) e st = (eval n e st).bind fun (x, st) => .ok (x.text, st) := by rw [textAt]; rfl
  rw [ev_asText, this]; dsimp only
  refine Sim.step (E.val _ _ _ _ S h) fun v st1 _ _ S1 ⟨g1, V⟩ => ?_
  exact (asText_eq S1 V).mono fun x ⟨g2, r⟩ => ⟨g1.trans g2, r⟩
theorem list_step' (l k s st) (S : State c s st) (h : IsL c.names c.c c.t l k) : Sim c (evalR (n + 1) 3 k c.t s) (evalAll (n + 1) l st) (fun s' _ a _ l => Grow s s' ∧ Wait s' l a) := by
  cases l with
  | nil =>
    rw [IsL] at h; obtain ⟨a, b, d, nd⟩ := h
    have : evalAll (n + 1) [] st = .ok ([], st) := by rw [evalAll] <;> first | rfl | simp
    rw [ev_nil _ _ _ _ nd.2.1, this]; exact Sim.ok rfl S ⟨Grow.refl _, rfl⟩
  | cons e l =>
    rw [IsL] at h; obtain ⟨a, b, d, nd, _, h1, h2⟩ := h
    have : evalAll (n + 1) (e :: l) st = (eval n e st).bind fun (x, st) => (evalAll n l st).bind fun (xs, st) => .ok (x :: xs, st) := by rw [evalAll]; rfl
    rw [ev_cons _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1, this]; dsimp only
    refine Sim.step (E.val _ _ _ _ S h1) fun x st1 _ _ S1 ⟨g1, V⟩ => ?_
    refine Sim.step (E.list _ _ _ _ S1 h2) fun xs st2 _ _ S2 ⟨g2, W⟩ => ?_
    exact (waitR_eq S2 (V.grow S1.laid g2) W).mono fun l ⟨g3, W⟩ => ⟨(g1.trans g2).trans g3, W⟩
theorem left_step (e k s st) (S : State c s st) (h : IsE c.names c.c c.t e k) : Sim c (evalR (n + 1) 4 k c.t s) (leftOf (n + 1) e st) (fun s' k a _ l => Grow s s' ∧ IsLeft c k a l) := by
  have pl := isPlace_eq h
  cases e with
  | name x =>
    rw [IsE] at h; obtain ⟨a, b, d, nd, hx⟩ := h
    have : leftOf (n + 1) (.name x) st = .ok (.var x, st) := by rw [leftOf]; rfl
    rw [ev_lname _ _ _ _ nd.2.1, nd.2.2.1, this]; exact Sim.ok rfl S ⟨Grow.refl _, rfl, hx⟩
  | field e =>
    rw [IsE] at h; obtain ⟨a, b, d, nd, hx⟩ := h
    have : leftOf (n + 1) (.field e) st = (numOf n e st).bind fun (m, st) => .ok (.field m, st) := by rw [leftOf]; rfl
    rw [ev_lfield _ _ _ _ nd.2.1, nd.2.2.1, this]; dsimp only
    refine Sim.step (E.num _ _ _ _ S hx) fun m st1 _ _ S1 ⟨g1, _, hm⟩ => ?_
    exact Sim.ok rfl S1 ⟨g1, rfl, hm⟩
  | index => rw [IsE] at h; exact h.elim
  | _ =>
    have np : ¬ (bget c.t k == 3 || bget c.t k == 4) = true := by
      intro z; rw [isPlace, if_pos z] at pl; exact absurd (show true = false from pl) (by decide)
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at np
    rw [ev_lbad _ _ _ _ np.1 np.2, leftOf]
    · exact Sim.wrong rfl rfl
    all_goals intros; simp_all
theorem block_step (l k s st) (S : State c s st) (h : IsB c.names c.c c.t l k) : Sim c (evalR (n + 1) 5 k c.t s) (exec (n + 1) (.block l) st) (fun _ k _ _ f => k = f.code) := by
  cases l with
  | nil =>
    rw [IsB] at h; obtain ⟨a, b, d, nd⟩ := h
    have : exec (n + 1) (.block []) st = .ok (.on, st) := by rw [exec]; rfl
    rw [ev_none _ _ _ _ nd.2.1, this]; exact Sim.ok rfl S rfl
  | cons x l =>
    rw [IsB] at h; obtain ⟨a, b, d, nd, h1, h2⟩ := h
    have : exec (n + 1) (.block (x :: l)) st = (exec n x st).bind fun (f, st) => (match f with | .on => exec n (.block l) | f => pure f : M Flow) st := by rw [exec]; rfl
    rw [ev_first _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1, this]; dsimp only
    refine Sim.step (E.stmt _ _ _ _ S h1) fun f st1 e1 e0 S1 kf => ?_
    rw [kf]
    cases f with
    | on => rw [if_neg (by decide)]; exact E.block _ _ _ _ S1 h2
    | _ => rw [if_pos (by decide)]; exact .inr (.inr ⟨e0, S1, kf⟩)
theorem stmt_step (x k s st) (S : State c s st) (h : IsS c.names c.c c.t x k) : Sim c (evalR (n + 1) 5 k c.t s) (exec (n + 1) x st) (fun _ k _ _ f => k = f.code) := by
  have nm := ofs_name
  have h' := h
  cases x <;> try rw [IsS] at h
  case printf es =>
    obtain ⟨a, b, d, nd, hl, ne⟩ := h
    obtain ⟨e, es, rfl⟩ : ∃ e l, es = e :: l := by cases es with | nil => exact absurd rfl ne | cons e l => exact ⟨e, l, rfl⟩
    have : exec (n + 1) (.printf (e :: es)) st = (evalAll n (e :: es) st).bind fun (l, st) => (match l with
        | f :: l => (lift (formatted (f.text.length + 1) f.text l) st).bind fun (w, st) => .ok (.on, { st with out := st.out ++ w })
        | [] => .error .program) := by
      rw [exec]; show (evalAll n (e :: es) st).bind _ = _; congr 1; funext p; obtain ⟨l, st⟩ := p
      cases l with
      | nil => rfl
      | cons f l =>
        show _ = (lift (formatted (f.text.length + 1) f.text l) st).bind _
        cases h : formatted (f.text.length + 1) f.text l <;> simp only [h] <;> rfl
    rw [ev_printf _ _ _ _ nd.2.1, nd.2.2.1, this]; dsimp only
    refine Sim.step (E.list _ _ _ _ S hl) fun l st1 hx _ S1 ⟨g1, W⟩ => ?_
    obtain ⟨y, ys, rfl⟩ := evalAll_one hx
    dsimp only; rw [printfR]
    refine Sim.step (formR_eq S1 y ys _ W) fun w st2 _ _ S2 ⟨g2, _, t2, l2⟩ => ?_
    generalize formR _ _ = r at *
    obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
    have := t2.le; have := S2.laid.hsize
    rw [hN, outAt_eq w N _ _ _ _ t2 (by omega)]
    rcases doneR_eq S2 (o := w) (o' := r.s.o ++ w) rfl with p | p | ⟨p1, p2, p3⟩
    · exact .inl p
    · exact .inr (.inl p)
    · exact .inr (.inr ⟨p1, p2, p3⟩)
  case forIn => exact h.elim
  case delete => exact h.elim
  case block l => exact block_step E l k s st S h
  case print es =>
    obtain ⟨a, b, d, nd, hl⟩ := h
    have ors : ∀ {s st}, State c s st → ∀ o, outName s.v s.h 5 o = o ++ (st.val (txt "ORS")).text := fun S o => outName_eq S 5 (by decide) (by rw [S.laid.names12 (by decide)]; exact nm.2.2.2.2.1) o
    obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
    cases es with
    | nil =>
      rw [IsL] at hl; obtain ⟨_, _, _, nd2⟩ := hl
      have : exec (n + 1) (.print []) st = (textOf "ORS" st).bind fun (r, st') => .ok (.on, { st' with out := st'.out ++ (st.line.text ++ r) }) := by rw [exec]; rfl
      rw [ev_line _ _ _ _ nd.2.1 (by rw [nd.2.2.1]; exact nd2.2.1), this, textOf_eq S nm.2.2.2.2.2, hN]
      obtain ⟨w, e, h1, h2⟩ := S.line
      have := h1.le; have := S.laid.hsize
      rw [bget_at' s 4 4 rfl, bget_at' s 5 5 rfl, outAt_eq w N _ _ _ _ h1 (by omega), ors S, e.text]
      rcases doneR_eq S (o := w ++ (st.val (txt "ORS")).text) (o' := s.o ++ w ++ (st.val (txt "ORS")).text) (by simp) with p | p | ⟨p1, p2, p3⟩
      · exact .inl p
      · exact .inr (.inl p)
      · exact .inr (.inr ⟨p1, p2, p3⟩)
    | cons e es =>
      have n21 : bget c.t a ≠ 21 := by rw [IsL] at hl; obtain ⟨_, _, _, nd2, _⟩ := hl; rw [nd2.2.1]; decide
      have : exec (n + 1) (.print (e :: es)) st = (evalAll n (e :: es) st).bind fun (l, st) => (textOf "OFS" st).bind fun (o, st) => (textOf "ORS" st).bind fun (r, st) => .ok (.on, { st with out := st.out ++ (joined o (l.map Val.text) ++ r) }) := by
        rw [exec]
        · rfl
        · intro z; cases z
      rw [ev_print _ _ _ _ nd.2.1 (by rw [nd.2.2.1]; exact n21), this, nd.2.2.1, hN]; dsimp only
      refine Sim.step (E.list _ _ _ _ S hl) fun l st1 _ _ S1 ⟨g1, W⟩ => ?_
      generalize evalR n 3 a c.t s = r at S1 g1 W ⊢
      dsimp only
      rw [textOf_eq S1 nm.2.1]; dsimp only [Except.bind]; rw [textOf_eq S1 nm.2.2.2.2.2]; dsimp only
      have lw : l.length < N := by
        have := W.length; have := S1.laid.p_le; omega
      rw [outList_eq S1 l N r.a r.s.o W lw, ors S1]
      rcases doneR_eq S1 (o := joined (st1.val (txt "OFS")).text (l.map Val.text) ++ (st1.val (txt "ORS")).text) (o' := r.s.o ++ joined (st1.val (txt "OFS")).text (l.map Val.text) ++ (st1.val (txt "ORS")).text) (by simp) with p | p | ⟨p1, p2, p3⟩
      · exact .inl p
      · exact .inr (.inl p)
      · exact .inr (.inr ⟨p1, p2, p3⟩)
  case expr e =>
    obtain ⟨a, b, d, nd, he⟩ := h
    have : exec (n + 1) (.expr e) st = (eval n e st).bind fun (_, st) => .ok (.on, st) := by rw [exec, discard_then]; rfl
    rw [ev_expr _ _ _ _ nd.2.1, nd.2.2.1, this]; dsimp only
    refine Sim.step (E.val _ _ _ _ S he) fun v st1 _ _ S1 _ => ?_
    rcases tidyUp_eq S1 with p | p | ⟨p1, p2, p3⟩
    · exact .inl p
    · exact .inr (.inl p)
    · exact .inr (.inr ⟨p1, p2, p3⟩)
  case ite e x y =>
    obtain ⟨a, b, d, nd, he, hx, hy⟩ := h
    have : exec (n + 1) (.ite e x y) st = (eval n e st).bind fun (v, st) => (if v.isTrue then exec n x else exec n y) st := by rw [exec]; rfl
    rw [ev_if _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1, nd.2.2.2.2, this]; dsimp only
    refine Sim.step (E.val _ _ _ _ S he) fun v st1 _ _ S1 ⟨_, V⟩ => ?_
    rw [isTrue1_eq S1.laid V]; dsimp only
    cases hv : v.isTrue with
    | true => rw [if_pos (by decide), if_pos rfl]; exact E.stmt _ _ _ _ S1 hx
    | false => rw [if_neg (by decide), if_neg (by decide)]; exact E.stmt _ _ _ _ S1 hy
  case loop e x y =>
    obtain ⟨a, b, d, nd, he, hx, hy⟩ := h
    have : exec (n + 1) (.loop e x y) st = (eval n e st).bind fun (v, st) => if v.isTrue then (exec n x st).bind fun (f, st) => (match f with
        | .on | .cont => fun st => (exec n y st).bind fun (_, st) => exec n (.loop e x y) st
        | .brk => pure .on
        | f => pure f : M Flow) st else .ok (.on, st) := by
      rw [exec]; show (eval n e st).bind _ = _; congr 1; funext p; obtain ⟨v, st⟩ := p; dsimp only
      cases v.isTrue
      · rfl
      · show (exec n x st).bind _ = _; congr 1; funext p; obtain ⟨f, st⟩ := p; dsimp only
        cases f
        · exact discard_then _ _ _
        · rfl
        · exact discard_then _ _ _
        · rfl
        · rfl
    rw [ev_loop _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1, nd.2.2.2.2, this]; dsimp only
    refine Sim.step (E.val _ _ _ _ S he) fun v st1 _ _ S1 ⟨_, V⟩ => ?_
    rw [isTrue1_eq S1.laid V]; dsimp only
    cases hv : v.isTrue with
    | false => rw [if_neg (by decide), if_neg (by decide)]; exact Sim.ok rfl S1 rfl
    | true =>
      rw [if_pos (by decide), if_pos rfl]
      refine Sim.step (E.stmt _ _ _ _ S1 hx) fun f st2 _ e0 S2 kf => ?_
      rw [kf]
      have go : Sim c (if ((evalR n 5 d c.t (evalR n 5 b c.t (evalR n 0 a c.t s).s).s).e != 0) = true then evalR n 5 d c.t (evalR n 5 b c.t (evalR n 0 a c.t s).s).s else evalR n 5 k c.t (evalR n 5 d c.t (evalR n 5 b c.t (evalR n 0 a c.t s).s).s).s)
          ((exec n y st2).bind fun (_, st) => exec n (.loop e x y) st) (fun _ k _ _ f => k = f.code) :=
        Sim.step (E.stmt _ _ _ _ S2 hy) fun _ st3 _ _ S3 _ => E.stmt _ _ _ _ S3 h'
      cases f with
      | on => rw [if_neg (by decide), if_neg (by decide)]; exact go
      | cont => rw [if_neg (by decide), if_neg (by decide)]; exact go
      | brk => rw [if_pos (by decide)]; exact Sim.ok rfl S2 rfl
      | next => rw [if_neg (by decide), if_pos (by decide)]; exact .inr (.inr ⟨e0, S2, kf⟩)
      | exit => rw [if_neg (by decide), if_pos (by decide)]; exact .inr (.inr ⟨e0, S2, kf⟩)
  case doWhile x e =>
    obtain ⟨a, b, d, nd, hx, he⟩ := h
    have : exec (n + 1) (.doWhile x e) st = (exec n x st).bind fun (f, st) => (match f with
        | .on | .cont => fun st => (eval n e st).bind fun (v, st) => if v.isTrue then exec n (.doWhile x e) st else .ok (.on, st)
        | .brk => pure .on
        | f => pure f : M Flow) st := by
      rw [exec]; show (exec n x st).bind _ = _; congr 1; funext p; obtain ⟨f, st⟩ := p; dsimp only
      cases f <;> first | rfl | (show (eval n e st).bind _ = _; congr 1; funext p; obtain ⟨v, st⟩ := p; dsimp only; cases v.isTrue <;> rfl)
    rw [ev_do _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1, this]; dsimp only
    refine Sim.step (E.stmt _ _ _ _ S hx) fun f st1 _ e0 S1 kf => ?_
    rw [kf]
    have go : Sim c (if ((evalR n 0 b c.t (evalR n 5 a c.t s).s).e != 0) = true then evalR n 0 b c.t (evalR n 5 a c.t s).s else
        if (isTrue1 (evalR n 0 b c.t (evalR n 5 a c.t s).s).s.h (evalR n 0 b c.t (evalR n 5 a c.t s).s).k (evalR n 0 b c.t (evalR n 5 a c.t s).s).a (evalR n 0 b c.t (evalR n 5 a c.t s).s).b == 1) = true then evalR n 5 k c.t (evalR n 0 b c.t (evalR n 5 a c.t s).s).s
        else ok3 (evalR n 0 b c.t (evalR n 5 a c.t s).s).s 0 0 0)
        ((eval n e st1).bind fun (v, st) => if v.isTrue then exec n (.doWhile x e) st else .ok (.on, st)) (fun _ k _ _ f => k = f.code) := by
      refine Sim.step (E.val _ _ _ _ S1 he) fun v st2 _ _ S2 ⟨_, V⟩ => ?_
      rw [isTrue1_eq S2.laid V]; dsimp only
      cases hv : v.isTrue with
      | false => rw [if_neg (by decide), if_neg (by decide)]; exact Sim.ok rfl S2 rfl
      | true => rw [if_pos (by decide), if_pos rfl]; exact E.stmt _ _ _ _ S2 h'
    cases f with
    | on => rw [if_neg (by decide), if_neg (by decide)]; exact go
    | cont => rw [if_neg (by decide), if_neg (by decide)]; exact go
    | brk => rw [if_pos (by decide)]; exact Sim.ok rfl S1 rfl
    | next => rw [if_neg (by decide), if_pos (by decide)]; exact .inr (.inr ⟨e0, S1, kf⟩)
    | exit => rw [if_neg (by decide), if_pos (by decide)]; exact .inr (.inr ⟨e0, S1, kf⟩)
  case brk => obtain ⟨a, b, d, nd⟩ := h; have : exec (n + 1) .brk st = .ok (.brk, st) := by rw [exec]; rfl
              rw [ev_jump _ _ _ _ 37 (by decide) nd.2.1, this]; exact Sim.ok rfl S rfl
  case cont => obtain ⟨a, b, d, nd⟩ := h; have : exec (n + 1) .cont st = .ok (.cont, st) := by rw [exec]; rfl
               rw [ev_jump _ _ _ _ 38 (by decide) nd.2.1, this]; exact Sim.ok rfl S rfl
  case next => obtain ⟨a, b, d, nd⟩ := h; have : exec (n + 1) .next st = .ok (.next, st) := by rw [exec]; rfl
               rw [ev_jump _ _ _ _ 39 (by decide) nd.2.1, this]; exact Sim.ok rfl S rfl
  case exit o =>
    cases o with
    | none =>
      rw [IsS] at h'; obtain ⟨a, b, d, nd⟩ := h'; have : exec (n + 1) (.exit none) st = .ok (.exit, st) := by rw [exec]; rfl
      rw [ev_jump _ _ _ _ 40 (by decide) nd.2.1, this]; exact Sim.ok rfl S rfl
    | some e =>
      rw [IsS] at h'; obtain ⟨a, b, d, nd, he⟩ := h'
      have : exec (n + 1) (.exit (some e)) st = (numOf n e st).bind fun (k, st) => .ok (.exit, { st with status := (k % 256).natAbs }) := by rw [exec]; rfl
      rw [ev_exit _ _ _ _ nd.2.1, nd.2.2.1, this]; dsimp only
      refine Sim.step (E.num _ _ _ _ S he) fun m st1 _ _ S1 ⟨_, _, hm⟩ => ?_
      exact Sim.ok rfl (S1.exit hm) rfl
end
theorem not_ere {names h T e k} (he : IsE names h T e k) (q : ∀ p, e ≠ .ere p) : bget T k ≠ 18 := by
  intro z
  have no : ∀ c : UInt64, c ≠ 18 → bget T k ≠ c := fun c h e => h (e.symm.trans z)
  cases e <;> rw [IsE] at he
  case ere p => exact q p rfl
  case index => exact he
  case isIn => exact he
  all_goals first
    | (obtain ⟨_, _, _, nd, _⟩ := he; exact absurd (nd.2.1.symm.trans z) (by decide))
    | (obtain ⟨_, _, nd, _⟩ := he; exact absurd (nd.2.1.symm.trans z) (by decide))
theorem pat_step {c : Ctx} {n : Nat} (E : Evals c n) (e k s st) (S : State c s st) (h : IsE c.names c.c c.t e k) :
    Sim c (evalR (n + 1) 6 k c.t s) (patAt' (n + 1) e st) (fun s' _ a b o => ∃ w, o = awkPattern w ∧ Grow s s' ∧ Str s'.h a b w ∧ Live s' a b) := by
  by_cases q : ∃ p, e = .ere p
  · obtain ⟨p, rfl⟩ := q
    rw [IsE] at h; obtain ⟨a, b, d, w, nd, hw, hp⟩ := h
    rw [ev_pat _ _ _ _ nd.2.1, nd.2.2.1, nd.2.2.2.1]
    exact Sim.ok (by rw [patAt']; rfl) S ⟨w, hp.symm, Grow.refl _, S.laid.str hw⟩
  · have q : ∀ p, e ≠ .ere p := fun p h => q ⟨p, h⟩
    rw [ev_patText _ _ _ _ (not_ere h q)]
    have : patAt' (n + 1) e st = (textAt n e st).bind fun (w, st) => .ok (awkPattern w, st) := by
      cases e <;> first | exact absurd rfl (q _) | (rw [patAt'] <;> first | rfl | (intro _ h; cases h))
    rw [this]
    have p := E.text _ _ _ _ S h
    cases hc : textAt n e st with
    | error => rw [hc] at p; exact p
    | ok r =>
      rw [hc] at p
      rcases p with p | p | ⟨p1, p2, g, _, t, l⟩
      · exact .inl p
      · exact .inr (.inl p)
      · exact .inr (.inr ⟨p1, p2, r.1, rfl, g, t, l⟩)
/-- **the interpreter**: as many steps as one likes -/
theorem evals (c : Ctx) (n : Nat) : Evals c n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e k s st S h
    · exact Sim.wrong (q := .steps) (by rw [eval]; rfl) rfl
    · exact Sim.wrong (q := .steps) (by rw [numOf]; rfl) rfl
    · exact Sim.wrong (q := .steps) (by rw [textAt]; rfl) rfl
    · exact Sim.wrong (q := .steps) (by rw [evalAll]; rfl) rfl
    · exact Sim.wrong (q := .steps) (by rw [leftOf]; rfl) rfl
    · exact Sim.wrong (q := .steps) (by rw [patAt']; rfl) rfl
    · exact Sim.wrong (q := .steps) (by rw [exec]; rfl) rfl
    · exact Sim.wrong (q := .steps) (by rw [exec]; rfl) rfl
  | succ n E =>
    refine ⟨fun e k s st S h => ?_, num_step E, text_step E, list_step' E, left_step E, pat_step E, stmt_step E, block_step E⟩
    by_cases q : ∃ f l, e = .call f l
    · obtain ⟨f, l, rfl⟩ := q; exact call_step E f l k s st S h
    · exact val_step E e k s st S h fun f l z => q ⟨f, l, z⟩
