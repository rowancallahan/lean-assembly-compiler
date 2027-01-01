-- uses: TreeExpr
/-! ### The levels -/
section
variable {names : List Bytes} {h w : Buf} {ws : List Word} (W : Words names h w ws) (sh : Short w)
include W sh
theorem isPlace_ne {T k e} (p : IsE names h T e k) : (isPlace T k != 1) = !isLeft e := by rw [bne, isPlace_eq p]
/-- a sign in front -/
theorem signNode_eq {i l} (a : At ws i l) : signNode (bget w i) = match l with | .op s :: _ => if s = "-" then 14 else if s = "+" then 15 else if s = "!" then 10 else 0 | _ => 0 := by
  cases a.kind W sh with
  | none c => rw [c]; rfl
  | num _ _ c => rw [c]; rfl
  | str _ _ c => rw [c]; rfl
  | ere _ _ _ c => rw [c]; rfl
  | name _ _ c => rw [c]; rfl
  | fn _ _ c => rw [c]; rfl
  | op s l c => exact sign_ok _ c
theorem assign_eq {i l} (a : At ws i l) : assignCode (bget w i) = match l with | .op s :: _ => ((assignOp s).map fun o => assignCode' o + 1).getD 0 | _ => 0 := by
  cases a.kind W sh with
  | none c => rw [c]; rfl
  | num _ _ c => rw [c]; rfl
  | str _ _ c => rw [c]; rfl
  | ere _ _ _ c => rw [c]; rfl
  | name _ _ c => rw [c]; rfl
  | fn _ _ c => rw [c]; rfl
  | op s l c => exact assign_ok _ c
theorem compare_eq {i l} (gt : Bool) (a : At ws i l) : compareCode (b1 gt) (bget w i) = match l with | .op s :: _ => ((cmpOp gt s).map fun o => o.code + 1).getD 0 | _ => 0 := by
  cases a.kind W sh with
  | none c => rw [c]; cases gt <;> rfl
  | num _ _ c => rw [c]; cases gt <;> rfl
  | str _ _ c => rw [c]; cases gt <;> rfl
  | ere _ _ _ c => rw [c]; cases gt <;> rfl
  | name _ _ c => rw [c]; cases gt <;> rfl
  | fn _ _ c => rw [c]; cases gt <;> rfl
  | op s l c => exact compare_ok gt _ c
theorem level_0 {n} (E : GoodE names h w ws n) (gt eq : Bool) (i : UInt64) (l : List Word) (t : Buf) (al : At ws i l) (rm : roomT t) :
    Parsed ws (IsE names h) t (exprAt (n + 1) gt eq 0 l) (valueAt (n + 1) 0 (b1 gt) (b1 eq) 0 0 i w t) := by
  have sp : exprAt (n + 1) gt eq 0 l = match exprAt n gt true 1 l with
      | some (c, .op "?" :: l) => match exprAt n gt true 0 l with
        | some (a, .op ":" :: l) => (exprAt n gt true 0 l).map fun (b, l) => (.cond c a b, l)
        | _ => none
      | r => r := by rfl
  rw [valueAt_0]; dsimp only
  have p : Parsed ws (IsE names h) t _ (valueAt n 0 (b1 gt) 1 1 0 i w t) := E gt true 1 1 i l t (by omega) rfl al rm
  refine Parsed.step p (fun e => by rw [sp, e]) fun c l1 e hc hl rm1 => ?_
  have th := p.this e
  generalize valueAt n 0 (b1 gt) 1 1 0 i w t = r at hc hl rm1 th ⊢
  rw [bne, hl.isOp W sh "?" 67 (by decide)]
  by_cases q : l1.head? = some (.op "?")
  · obtain ⟨l1, rfl⟩ := headOp q
    rw [if_neg (by simp)]
    have p2 : Parsed ws (IsE names h) r.t _ (valueAt n 0 (b1 gt) 1 0 0 (r.i + 3) w r.t) := E gt true 0 0 _ l1 r.t (by omega) rfl (hl.word W sh).2 rm1
    have sp2 : exprAt (n + 1) gt eq 0 l = match exprAt n gt true 0 l1 with
        | some (a, .op ":" :: l) => (exprAt n gt true 0 l).map fun (b, l) => (.cond c a b, l)
        | _ => none := by rw [sp, e]; rfl
    refine Parsed.step p2 (fun e => by rw [sp2, e]) fun a l2 e2 ha hl2 rm2 => ?_
    have g1 := p2.grow
    generalize valueAt n 0 (b1 gt) 1 0 0 (r.i + 3) w r.t = r2 at ha hl2 rm2 g1 ⊢
    rw [bne, hl2.isOp W sh ":" 68 (by decide)]
    by_cases q : l2.head? = some (.op ":")
    · obtain ⟨l2, rfl⟩ := headOp q
      rw [if_neg (by simp)]
      have p3 : Parsed ws (IsE names h) r2.t _ (valueAt n 0 (b1 gt) 1 0 0 (r2.i + 3) w r2.t) := E gt true 0 0 _ l2 r2.t (by omega) rfl (hl2.word W sh).2 rm2
      have sp3 : exprAt (n + 1) gt eq 0 l = (exprAt n gt true 0 l2).map fun (b, l) => (.cond c a b, l) := by rw [sp2, e2]; rfl
      refine Parsed.step p3 (fun e => by rw [sp3, e]; rfl) fun b l3 e3 hb hl3 rm3 => ?_
      have g2 := p3.grow
      rw [sp3, e3]
      exact Parsed.node rm3 hl3 fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, _, nd, hc.grow ((g1.trans g2).trans g) hT, ha.grow (g2.trans g) hT, hb.grow g hT⟩
    · rw [if_pos (by simp [q])]
      have : exprAt (n + 1) gt eq 0 l = none := by rw [sp2, e2]; dsimp only; split <;> simp_all
      rw [this]; exact Parsed.fail rm2
  · rw [if_pos (by simp [q])]
    have : exprAt (n + 1) gt eq 0 l = some (c, l1) := by rw [sp, e]; dsimp only; split <;> simp_all
    rw [this]; exact th
theorem level_5 {n} (E : GoodE names h w ws n) (gt eq : Bool) (i : UInt64) (l : List Word) (t : Buf) (al : At ws i l) (rm : roomT t) :
    Parsed ws (IsE names h) t (exprAt (n + 1) gt eq 5 l) (valueAt (n + 1) 0 (b1 gt) (b1 eq) 5 0 i w t) := by
  have sp : exprAt (n + 1) gt eq 5 l = match exprAt n gt true 6 l with
      | some (a, .op s :: l) => match cmpOp gt s with
        | some o => (exprAt n gt true 6 l).map fun (b, l) => (.cmp o a b, l)
        | none => some (a, .op s :: l)
      | r => r := by rfl
  rw [valueAt_5]; dsimp only
  have p : Parsed ws (IsE names h) t _ (valueAt n 0 (b1 gt) 1 6 0 i w t) := E gt true 6 6 i l t (by omega) rfl al rm
  refine Parsed.step p (fun e => by rw [sp, e]) fun a l1 e ha hl rm1 => ?_
  have th := p.this e
  generalize valueAt n 0 (b1 gt) 1 6 0 i w t = r at ha hl rm1 th ⊢
  have C := compare_eq W sh gt hl
  -- no comparison follows
  have rest : compareCode (b1 gt) (bget w r.i) = 0 → exprAt (n + 1) gt eq 5 l = some (a, l1) → Parsed ws (IsE names h) r.t (exprAt (n + 1) gt eq 5 l) (if (compareCode (b1 gt) (bget w r.i) == 0) = true then r else
      if ((valueAt n 0 (b1 gt) 1 6 0 (r.i + 3) w r.t).ok != 1) = true then valueAt n 0 (b1 gt) 1 6 0 (r.i + 3) w r.t else
        node (valueAt n 0 (b1 gt) 1 6 0 (r.i + 3) w r.t).t (valueAt n 0 (b1 gt) 1 6 0 (r.i + 3) w r.t).i 11 r.k (valueAt n 0 (b1 gt) 1 6 0 (r.i + 3) w r.t).k (compareCode (b1 gt) (bget w r.i) - 1)) := by
    intro h1 h2; rw [h1, if_pos (by decide), h2]; exact th
  cases l1 with
  | nil => exact rest C (by rw [sp, e])
  | cons x l1 => cases x with
    | op s =>
      cases o : cmpOp gt s with
      | none => exact rest (by rw [C]; dsimp only; rw [o]; rfl) (by rw [sp, e]; dsimp only; rw [o])
      | some o' =>
        dsimp only at C; rw [o] at C
        have C : compareCode (b1 gt) (bget w r.i) = o'.code + 1 := C
        have sp2 : exprAt (n + 1) gt eq 5 l = (exprAt n gt true 6 l1).map fun (b, l) => (.cmp o' a b, l) := by rw [sp, e]; dsimp only; rw [o]
        rw [C, if_neg (by cases o' <;> decide), show o'.code + 1 - 1 = o'.code by simp]
        have p2 : Parsed ws (IsE names h) r.t _ (valueAt n 0 (b1 gt) 1 6 0 (r.i + 3) w r.t) := E gt true 6 6 _ l1 r.t (by omega) rfl (hl.word W sh).2 rm1
        refine Parsed.step p2 (fun e => by rw [sp2, e]; rfl) fun b l2 e2 hb hl2 rm2 => ?_
        have g1 := p2.grow
        rw [sp2, e2]
        exact Parsed.node rm2 hl2 fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, nd, ha.grow (g1.trans g) hT, hb.grow g hT⟩
    | _ => exact rest C (by rw [sp, e])
theorem level_9 {n} (E : GoodE names h w ws n) (gt eq : Bool) (i : UInt64) (l : List Word) (t : Buf) (al : At ws i l) (rm : roomT t) :
    Parsed ws (IsE names h) t (exprAt (n + 1) gt eq 9 l) (valueAt (n + 1) 0 (b1 gt) (b1 eq) 9 0 i w t) := by
  have C := signNode_eq W sh al
  rw [valueAt_9]
  have rest : signNode (bget w i) = 0 → exprAt (n + 1) gt eq 9 l = exprAt n gt eq 10 l → Parsed ws (IsE names h) t (exprAt (n + 1) gt eq 9 l) (if (signNode (bget w i) == 0) = true then valueAt n 0 (b1 gt) (b1 eq) 10 0 i w t else
      let r := valueAt n 0 (b1 gt) 0 9 0 (i + 3) w t; if (r.ok != 1) = true then r else node r.t r.i (signNode (bget w i)) r.k 0 0) := by
    intro h1 h2; rw [h1, if_pos (by decide), h2]; exact E gt eq 10 10 i l t (by omega) rfl al rm
  have one : ∀ (s : String) (c : UInt64) (f : Expr → Expr) (l' : List Word), l = .op s :: l' → signNode (bget w i) = c → c ≠ 0 → exprAt (n + 1) gt eq 9 l = (exprAt n gt false 9 l').map (fun (a, l) => (f a, l)) →
      (∀ T k a x, Node T k c a 0 0 → IsE names h T x a → IsE names h T (f x) k) → Parsed ws (IsE names h) t (exprAt (n + 1) gt eq 9 l) (if (signNode (bget w i) == 0) = true then valueAt n 0 (b1 gt) (b1 eq) 10 0 i w t else
      let r := valueAt n 0 (b1 gt) 0 9 0 (i + 3) w t; if (r.ok != 1) = true then r else node r.t r.i (signNode (bget w i)) r.k 0 0) := by
    intro s c f l' hl h1 h2 h3 h4
    subst hl
    rw [h1, if_neg (by simpa using h2), h3]
    have p : Parsed ws (IsE names h) t _ (valueAt n 0 (b1 gt) 0 9 0 (i + 3) w t) := E gt false 9 9 _ l' t (by omega) rfl (al.word W sh).2 rm
    refine Parsed.step p (fun e => by rw [e]; rfl) fun a l1 e ha hl rm1 => ?_
    rw [e]; exact Parsed.node rm1 hl fun T k g hT _ nd => h4 T k _ a nd (ha.grow g hT)
  cases l with
  | nil => exact rest C rfl
  | cons x l => cases x with
    | op s =>
      dsimp only at C
      by_cases q1 : s = "-"
      · subst q1; exact one "-" 14 .neg l rfl C (by decide) rfl fun T k a x nd h1 => by rw [IsE]; exact ⟨_, _, _, nd, h1⟩
      by_cases q2 : s = "+"
      · subst q2; exact one "+" 15 .pos l rfl C (by decide) rfl fun T k a x nd h1 => by rw [IsE]; exact ⟨_, _, _, nd, h1⟩
      by_cases q3 : s = "!"
      · subst q3; exact one "!" 10 .not l rfl C (by decide) rfl fun T k a x nd h1 => by rw [IsE]; exact ⟨_, _, _, nd, h1⟩
      refine rest (by rw [C]; simp [q1, q2, q3]) ?_
      rw [exprAt.eq_def]; dsimp only; split <;> simp_all
    | _ => exact rest C rfl
theorem level_10 {n} (E : GoodE names h w ws n) (gt eq : Bool) (i : UInt64) (l : List Word) (t : Buf) (al : At ws i l) (rm : roomT t) :
    Parsed ws (IsE names h) t (exprAt (n + 1) gt eq 10 l) (valueAt (n + 1) 0 (b1 gt) (b1 eq) 10 0 i w t) := by
  have sp : exprAt (n + 1) gt eq 10 l = match exprAt n gt eq 11 l with
      | some (a, .op "^" :: l) => (exprAt n gt false 9 l).map fun (b, l) => (.calc' .pow a b, l)
      | r => r := by rfl
  rw [valueAt_10]; dsimp only
  have p : Parsed ws (IsE names h) t _ (valueAt n 0 (b1 gt) (b1 eq) 11 0 i w t) := E gt eq 11 11 i l t (by omega) rfl al rm
  refine Parsed.step p (fun e => by rw [sp, e]) fun a l1 e ha hl rm1 => ?_
  have th := p.this e
  generalize valueAt n 0 (b1 gt) (b1 eq) 11 0 i w t = r at ha hl rm1 th ⊢
  rw [bne, hl.isOp W sh "^" 60 (by decide)]
  by_cases q : l1.head? = some (.op "^")
  · obtain ⟨l1, rfl⟩ := headOp q
    rw [if_neg (by simp)]
    have p2 : Parsed ws (IsE names h) r.t _ (valueAt n 0 (b1 gt) 0 9 0 (r.i + 3) w r.t) := E gt false 9 9 _ l1 r.t (by omega) rfl (hl.word W sh).2 rm1
    have sp2 : exprAt (n + 1) gt eq 10 l = (exprAt n gt false 9 l1).map fun (b, l) => (.calc' .pow a b, l) := by rw [sp, e]; rfl
    refine Parsed.step p2 (fun e => by rw [sp2, e]; rfl) fun b l2 e2 hb hl2 rm2 => ?_
    have g1 := p2.grow
    rw [sp2, e2]
    exact Parsed.node rm2 hl2 fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, nd, ha.grow (g1.trans g) hT, hb.grow g hT⟩
  · rw [if_pos (by simp [q])]
    have : exprAt (n + 1) gt eq 10 l = some (a, l1) := by rw [sp, e]; dsimp only; split <;> simp_all
    rw [this]; exact th
theorem level_row {n} (E : GoodE names h w ws n) (M : GoodM names h w ws n) (gt eq : Bool) (lv : Nat) (u i : UInt64) (l : List Word) (t : Buf) (hu : u ∈ rows) (e1 : u = lv.toUInt64) (hl : lv ∈ [1, 2, 3, 4, 6, 7, 8]) (al : At ws i l) (rm : roomT t) :
    Parsed ws (IsE names h) t (exprAt (n + 1) gt eq lv l) (valueAt (n + 1) 0 (b1 gt) (b1 eq) u 0 i w t) := by
  have sp : exprAt (n + 1) gt eq lv l = (exprAt n gt (eq || lv < 5) (lv + 1) l).bind fun (a, l) => moreOf n gt lv a l := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have facts : u + 1 = (lv + 1).toUInt64 ∧ (if (b1 eq == 1 || decide (u < 5)) = true then 1 else 0 : UInt64) = b1 (eq || lv < 5) ∧ lv < 12 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [e1]; cases eq <;> decide)
  rw [valueAt_row _ _ _ _ _ _ _ _ hu, sp]; dsimp only; rw [facts.2.1]
  refine Parsed.step (E gt _ (lv + 1) _ i l t (by omega) facts.1 al rm) (fun e => by rw [e]; rfl) fun a l1 e ha hl rm1 => ?_
  rw [e]; exact M gt lv u _ _ a l1 _ hu e1 (by omega) hl rm1 ha
theorem steps_ok : ∀ p ∈ opCodes, (p.2 == 35) = decide (p.1 = "++") ∧ (p.2 == 36) = decide (p.1 = "--") := by clear W sh; decide
theorem level_11 {n} (E : GoodE names h w ws n) (gt eq : Bool) (i : UInt64) (l : List Word) (t : Buf) (al : At ws i l) (rm : roomT t) :
    Parsed ws (IsE names h) t (exprAt (n + 1) gt eq 11 l) (valueAt (n + 1) 0 (b1 gt) (b1 eq) 11 0 i w t) := by
  rw [valueAt_11]; dsimp only
  have cp := al.isOp W sh "++" 35 (by decide)
  have cm := al.isOp W sh "--" 36 (by decide)
  by_cases pre : l.head? = some (.op "++") ∨ l.head? = some (.op "--")
  · -- in front
    obtain ⟨s, l, rfl, hs⟩ : ∃ s l', l = .op s :: l' ∧ (s = "++" ∨ s = "--") := by
      rcases pre with q | q <;> obtain ⟨l', rfl⟩ := headOp q
      · exact ⟨_, l', rfl, .inl rfl⟩
      · exact ⟨_, l', rfl, .inr rfl⟩
    have c2 : (bget w i == 35 || bget w i == 36) = true := by rw [cp, cm]; simpa using pre
    have sp : exprAt (n + 1) gt eq 11 (.op s :: l) = (exprAt n gt false 12 l).bind fun (x, l) => if isLeft x then some (.incr true (if s = "++" then 1 else -1) x, l) else none := by
      rcases hs with rfl | rfl <;> rfl
    have num : IsNum (stepBy (bget w i)) (if s = "++" then 1 else -1) := by
      have cs : (bget w i == 35) = decide (s = "++") := by rw [cp]; simp
      rw [stepBy, cs]; rcases hs with rfl | rfl
      · exact ⟨by decide, by decide⟩
      · exact ⟨by decide, by decide⟩
    rw [c2, if_pos rfl]
    have p : Parsed ws (IsE names h) t _ (valueAt n 0 (b1 gt) 0 12 0 (i + 3) w t) := E gt false 12 12 _ l t (by omega) rfl (al.word W sh).2 rm
    refine Parsed.step p (fun e => by rw [sp, e]; rfl) fun x l1 e hx hl rm1 => ?_
    rw [if_pos rfl, isPlace_eq hx, sp, e]; simp only [Option.bind_some]
    cases q : isLeft x with
    | true => rw [if_pos rfl, if_pos rfl]; exact Parsed.node rm1 hl fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, nd, hx.grow g hT, num⟩
    | false => rw [if_neg (by decide), if_neg (by decide)]; exact Parsed.fail rm1
  · have c2 : (bget w i == 35 || bget w i == 36) = false := by rw [cp, cm]; simpa using pre
    have sp : exprAt (n + 1) gt eq 11 l = match exprAt n gt false 12 l with
        | some (x, .op s :: l) => if !isLeft x then some (x, .op s :: l) else
          if s = "++" then some (.incr false 1 x, l) else if s = "--" then some (.incr false (-1) x, l) else match (if eq then assignOp s else none) with
          | some o => (exprAt n gt true 0 l).map fun (e, l) => (.assign o x e, l)
          | none => some (x, .op s :: l)
        | r => r := by
      have no : stepSign l = none := by
        cases l with
        | nil => rfl
        | cons x l => cases x with
          | op s => rw [stepSign, if_neg (fun q => pre (.inl (by rw [q]; rfl))), if_neg (fun q => pre (.inr (by rw [q]; rfl)))]
          | _ => rfl
      rw [exprAt]; rw [no]; try rfl
    rw [c2, if_neg (show ¬ false = true by decide)]
    have p : Parsed ws (IsE names h) t _ (valueAt n 0 (b1 gt) 0 12 0 i w t) := E gt false 12 12 _ l t (by omega) rfl al rm
    refine Parsed.step p (fun e => by rw [sp, e]) fun x l1 e hx hl rm1 => ?_
    have th := p.this e
    generalize valueAt n 0 (b1 gt) 0 12 0 i w t = r at hx hl rm1 th ⊢
    rw [if_neg (show ¬ false = true by decide), isPlace_ne W sh hx]
    have A := assign_eq W sh hl
    have ds := hl.isOp W sh "++" 35 (by decide)
    have dm := hl.isOp W sh "--" 36 (by decide)
    cases q : isLeft x with
    | false =>
      have : exprAt (n + 1) gt eq 11 l = some (x, l1) := by rw [sp, e]; dsimp only; split <;> simp_all
      rw [this, if_pos (by decide)]; exact th
    | true =>
      rw [if_neg (by decide)]
      cases l1 with
      | nil =>
        rw [ds, dm, if_neg (by decide), show assignCode (bget w r.i) = 0 from A, if_pos (by simp), sp, e]; exact th
      | cons y l1 => cases y with
        | op s =>
          have sp2 : exprAt (n + 1) gt eq 11 l = if s = "++" then some (.incr false 1 x, l1) else if s = "--" then some (.incr false (-1) x, l1) else match (if eq then assignOp s else none) with
            | some o => (exprAt n gt true 0 l1).map fun (e, l) => (.assign o x e, l)
            | none => some (x, .op s :: l1) := by rw [sp, e]; dsimp only; rw [q]; rfl
          have nx := (hl.word W sh).2
          have dd : (bget w r.i == 35) = decide (s = "++") := by rw [ds]; simp
          by_cases q1 : s = "++"
          · subst q1; rw [ds, if_pos (by simp), sp2, if_pos rfl]
            exact Parsed.node rm1 nx fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, nd, hx.grow g hT, by rw [stepBy, dd]; exact ⟨by decide, by decide⟩⟩
          by_cases q2 : s = "--"
          · subst q2; rw [ds, dm, if_pos (by simp), sp2, if_neg (by decide), if_pos rfl]
            exact Parsed.node rm1 nx fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, nd, hx.grow g hT, by rw [stepBy, dd]; exact ⟨by decide, by decide⟩⟩
          rw [ds, dm, if_neg (by simp [q1, q2])]
          rw [if_neg q1, if_neg q2] at sp2
          dsimp only at A
          cases eq with
          | false => rw [if_pos (by simp [b1]), sp2]; exact th
          | true =>
            rw [if_pos rfl] at sp2
            cases o : assignOp s with
            | none => rw [o] at sp2 A; rw [A, if_pos (by simp), sp2]; exact th
            | some o' =>
              rw [o] at sp2 A
              have A : assignCode (bget w r.i) = assignCode' o' + 1 := A
              have nz : assignCode' o' + 1 ≠ 0 := by cases o' with | none => decide | some o' => cases o' <;> decide
              rw [A, if_neg (by simp [b1, nz]), show assignCode' o' + 1 - 1 = assignCode' o' by simp, sp2]
              have p2 : Parsed ws (IsE names h) r.t _ (valueAt n 0 (b1 gt) 1 0 0 (r.i + 3) w r.t) := E gt true 0 0 _ l1 r.t (by omega) rfl nx rm1
              refine Parsed.step p2 (fun e => by rw [e]; rfl) fun b l2 e2 hb hl2 rm2 => ?_
              have g1 := p2.grow
              rw [e2]; exact Parsed.node rm2 hl2 fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, nd, hx.grow (g1.trans g) hT, hb.grow g hT⟩
        | _ => rw [ds, dm, if_neg (by simp), show assignCode (bget w r.i) = 0 from A, if_pos (by simp), sp, e]; exact th
theorem length_ok : ∀ k < 11, ∀ g, fnCodes[k]? = some g → (k = 0 ↔ g = "length") := by
  clear W sh; intro i hi f hf; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (cases hf; decide)
theorem closing {i l} (a : At ws i l) : (bget w i != 50) = !decide (l.head? = some (.op ")")) := by rw [bne, a.isOp W sh ")" 50 (by decide)]
theorem level_12 {n} (E : GoodE names h w ws n) (L : GoodL names h w ws n) (gt eq : Bool) (i : UInt64) (l : List Word) (t : Buf) (al : At ws i l) (rm : roomT t) :
    Parsed ws (IsE names h) t (exprAt (n + 1) gt eq 12 l) (valueAt (n + 1) 0 (b1 gt) (b1 eq) 12 0 i w t) := by
  rw [valueAt_12]; dsimp only
  cases al.kind W sh with
  | none c => rw [c, if_neg (by simp (decide := true)), if_pos (by decide)]; exact Parsed.fail rm
  | num m l c c1 nx => rw [c, if_pos (by simp (decide := true))]; exact Parsed.node rm nx fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, _, nd, c1⟩
  | str s l c c1 nx => rw [c, if_pos (by simp (decide := true))]; exact Parsed.node rm nx fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, _, nd, c1⟩
  | ere s p l c c1 c2 nx =>
    have : exprAt (n + 1) gt eq 12 (.ere s :: l) = some (.ere p, l) := by rw [exprAt]; rw [c2]; rfl
    rw [c, if_pos (by simp (decide := true)), this]; exact Parsed.node rm nx fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, _, s, nd, c1, c2⟩
  | name x l c c1 nx =>
    have ob := nx.isOp W sh "[" 51 (by decide)
    by_cases q : l.head? = some (.op "[")
    rotate_left
    · rw [c, if_pos (by rw [bne, ob]; simp [q])]
      have : exprAt (n + 1) gt eq 12 (.name x :: l) = some (.name x, l) := by
        have := fun l' (e : l = .op "[" :: l') => q (by rw [e]; rfl)
        rw [exprAt.eq_def]; dsimp only; split <;> simp_all
      rw [this]; exact Parsed.node rm nx fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, _, nd, c1⟩
    obtain ⟨l, rfl⟩ := headOp q
    have nx2 := (nx.word W sh).2
    rw [show i + 3 + 3 = i + 6 by rw [UInt64.add_assoc]; rfl] at nx2
    rw [c, if_neg (by rw [bne, ob]; simp (decide := true)), if_neg (by decide), if_neg (by simp (decide := true)), if_neg (by simp (decide := true)),
      if_neg (show ¬ ((3 : UInt64) == 70) = true by decide), if_neg (show ¬ ((3 : UInt64) == 49) = true by decide)]
    simp only [show ((3 : UInt64) == 70) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, Bool.false_eq_true, if_false, if_true]
    have sp : exprAt (n + 1) gt eq 12 (.name x :: .op "[" :: l) = match argsAt n true l with
        | some (i, .op "]" :: l) => some (.index x i, l)
        | _ => none := rfl
    have p : Parsed ws (IsArgs names h) t _ (valueAt n 2 1 0 0 0 (i + 6) w t) := L true _ l t nx2 rm
    refine Parsed.step p (fun e => by rw [sp, e]) fun es l1 e hs hl rm1 => ?_
    rw [bne, hl.isOp W sh "]" 52 (by decide)]
    by_cases q : l1.head? = some (.op "]")
    · obtain ⟨l1, rfl⟩ := headOp q
      have sp2 : exprAt (n + 1) gt eq 12 (.name x :: .op "[" :: l) = some (.index x es, l1) := by rw [sp, e]; rfl
      rw [sp2, if_neg (by simp)]
      exact Parsed.node rm1 (hl.word W sh).2 fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, _, nd, c1, hs.1.grow g hT, hs.2.1⟩
    · rw [if_pos (by simp [q])]
      have : exprAt (n + 1) gt eq 12 (.name x :: .op "[" :: l) = none := by rw [sp, e]; split <;> simp_all
      rw [this]; exact Parsed.fail rm1
  | fn f l c c1 c2 nx =>
    have o1 := nx.isOp W sh "(" 49 (by decide)
    have f0 : (bget w (i + 1) == 0) = decide (f = "length") := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← length_ok W sh _ c2 f c1, ← UInt64.toNat_inj]; rfl
    rw [c, if_neg (by simp (decide := true)), if_neg (by decide), f0, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((4 : UInt64) == 70) = false from rfl, show ((4 : UInt64) == 49) = false from rfl, bne, o1]
    simp only [Bool.true_and, Bool.false_eq_true, if_false]
    -- without values
    have empty : ∀ (j : UInt64) (l' : List Word), f = "length" → At ws j l' → Parsed ws (IsE names h) t (some (.call "length" [], l')) (if ((node t j 21 0 0 0).ok != 1) = true then node t j 21 0 0 0 else node (node t j 21 0 0 0).t (node t j 21 0 0 0).i 17 0 (node t j 21 0 0 0).k 0) := by
      intro j l' hf aj
      have p : Parsed ws (IsL names h) t (some ([], l')) (node t j 21 0 0 0) := Parsed.node rm aj fun T k g hT _ nd => by rw [IsL]; exact ⟨_, _, _, nd⟩
      refine Parsed.step p (fun e => by cases e) fun x l1 e hx hl rm1 => ?_
      cases e
      exact Parsed.node rm1 hl fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, _, nd, rfl, by decide, rfl, hx.grow g hT⟩
    by_cases op : l.head? = some (.op "(")
    · obtain ⟨l, rfl⟩ := headOp op
      obtain ⟨_, nx2⟩ := nx.word W sh
      have i6 : i + 3 + 3 = i + 6 := by rw [UInt64.add_assoc]; rfl
      have i9 : i + 6 + 3 = i + 9 := by rw [UInt64.add_assoc]; rfl
      rw [i6] at nx2
      have o2 := nx2.isOp W sh ")" 50 (by decide)
      rw [show decide ((Word.op "(" :: l).head? = some (.op "(")) = true by simp, o2]
      simp only [Bool.not_true, Bool.false_or, Bool.and_false, Bool.false_eq_true, if_false, if_true]
      by_cases e0 : f = "length" ∧ l.head? = some (.op ")")
      · obtain ⟨rfl, q⟩ := e0
        obtain ⟨l, rfl⟩ := headOp q
        rw [if_pos (by simp), show exprAt (n + 1) gt eq 12 (.fn "length" :: .op "(" :: .op ")" :: l) = some (.call "length" [], l) from rfl]
        exact empty (i + 9) l rfl (by have := (nx2.word W sh).2; rwa [i9] at this)
      · rw [if_neg (by simpa using e0)]
        have sp : exprAt (n + 1) gt eq 12 (.fn f :: .op "(" :: l) = match argsAt n true l with
            | some (es, .op ")" :: l) => if arity f es.length then some (.call f es, l) else none
            | _ => none := by
          rw [exprAt, if_neg e0]; try rfl
        have p : Parsed ws (IsArgs names h) t _ (valueAt n 2 1 0 0 0 (i + 6) w t) := L true _ l t nx2 rm
        refine Parsed.step p (fun e => by rw [sp, e]) fun es l1 e hs hl rm1 => ?_
        have cn := hs.count.1
        have len : 1 ≤ es.length := by have := hs.2.1; cases es with | nil => exact absurd rfl this | cons => simp
        generalize valueAt n 2 1 0 0 0 (i + 6) w t = r at hs hl rm1 cn ⊢
        rw [closing W sh hl, bne, arity_ok _ c2 f c1 _ (by rw [cn]; exact len), cn]
        by_cases q : l1.head? = some (.op ")")
        · obtain ⟨l1, rfl⟩ := headOp q
          have sp2 : exprAt (n + 1) gt eq 12 (.fn f :: .op "(" :: l) = if arity f es.length then some (.call f es, l1) else none := by rw [sp, e]; rfl
          rw [sp2]
          cases ar : arity f es.length with
          | true =>
            rw [if_pos rfl, if_neg (by simp)]
            exact Parsed.node rm1 (hl.word W sh).2 fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, _, nd, c1, c2, ar, hs.1.grow g hT⟩
          | false => rw [if_neg (by decide), if_pos (by simp)]; exact Parsed.fail rm1
        · rw [if_pos (by simp [q])]
          have : exprAt (n + 1) gt eq 12 (.fn f :: .op "(" :: l) = none := by rw [sp, e]; split <;> simp_all
          rw [this]; exact Parsed.fail rm1
    · have plain : exprAt (n + 1) gt eq 12 (.fn f :: l) = if f = "length" then some (.call "length" [], l) else none := by
        cases l with
        | nil => rfl
        | cons x l => cases x with
          | op s => rw [exprAt]; rintro l' q; cases q; exact op rfl
          | _ => rfl
      rw [show decide (l.head? = some (.op "(")) = false by simpa using op]
      simp only [Bool.not_false, Bool.true_or, Bool.and_true, Bool.true_and, if_true, Bool.false_eq_true, if_false]
      by_cases fl : f = "length"
      · subst fl; rw [if_pos (by simp)]
        have : exprAt (n + 1) gt eq 12 (.fn "length" :: l) = some (.call "length" [], l) := by rw [plain, if_pos rfl]
        rw [this]; exact empty (i + 3) l rfl nx
      · rw [if_neg (by simpa using fl)]
        have : exprAt (n + 1) gt eq 12 (.fn f :: l) = none := by rw [plain, if_neg fl]
        rw [this]; exact Parsed.fail rm
  | op s l c nx =>
    have k16 := (opCodes_ok _ c).1
    have small : ∀ d : UInt64, d.toNat < 16 → (bget w i == d) = false := by intro d hd; rw [beq_eq_false_iff_ne]; intro q; simp only at k16; rw [q] at k16; omega
    have o70 := al.isOp W sh "$" 70 (by decide)
    have o49 := al.isOp W sh "(" 49 (by decide)
    simp only [List.head?_cons, Option.some.injEq, Word.op.injEq] at o70 o49
    simp only [small 1 (by decide), small 2 (by decide), small 3 (by decide), small 4 (by decide), small 5 (by decide), bne, o70, o49, Bool.or_self, Bool.false_and, Bool.not_false, Bool.and_true, Bool.false_eq_true, if_false]
    by_cases d : s = "$"
    · subst d
      simp only [decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false, if_true]
      have sg := signNode_eq W sh nx
      have cp := nx.isOp W sh "++" 35 (by decide)
      have cm := nx.isOp W sh "--" 36 (by decide)
      -- on which level the value behind it is read
      have key : ∀ (lv : Nat) (u : UInt64), lv ≤ 12 → u = lv.toUInt64 → (if (!(signNode (bget w (i + 3)) == 0)) = true then 9 else if (bget w (i + 3) == 35 || bget w (i + 3) == 36) = true then 11 else 12) = u →
          exprAt (n + 1) gt eq 12 (.op "$" :: l) = (exprAt n gt false lv l).map (fun (e, l) => (.field e, l)) →
          Parsed ws (IsE names h) t (exprAt (n + 1) gt eq 12 (.op "$" :: l)) (if (!((valueAt n 0 (b1 gt) 0 (if (!(signNode (bget w (i + 3)) == 0)) = true then 9 else if (bget w (i + 3) == 35 || bget w (i + 3) == 36) = true then 11 else 12) 0 (i + 3) w t).ok == 1)) = true then (valueAt n 0 (b1 gt) 0 (if (!(signNode (bget w (i + 3)) == 0)) = true then 9 else if (bget w (i + 3) == 35 || bget w (i + 3) == 36) = true then 11 else 12) 0 (i + 3) w t) else
            node (valueAt n 0 (b1 gt) 0 (if (!(signNode (bget w (i + 3)) == 0)) = true then 9 else if (bget w (i + 3) == 35 || bget w (i + 3) == 36) = true then 11 else 12) 0 (i + 3) w t).t (valueAt n 0 (b1 gt) 0 (if (!(signNode (bget w (i + 3)) == 0)) = true then 9 else if (bget w (i + 3) == 35 || bget w (i + 3) == 36) = true then 11 else 12) 0 (i + 3) w t).i 4 (valueAt n 0 (b1 gt) 0 (if (!(signNode (bget w (i + 3)) == 0)) = true then 9 else if (bget w (i + 3) == 35 || bget w (i + 3) == 36) = true then 11 else 12) 0 (i + 3) w t).k 0 0) := by
        intro lv u h1 h2 h3 h4
        rw [h3, h4]
        have p : Parsed ws (IsE names h) t _ (valueAt n 0 (b1 gt) 0 u 0 (i + 3) w t) := E gt false lv u _ l t h1 h2 nx rm
        refine Parsed.step p (fun e => by rw [e]; rfl) fun e l1 e1 he hl rm1 => ?_
        rw [e1]; exact Parsed.node rm1 hl fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, _, nd, he.grow g hT⟩
      cases l with
      | nil => exact key 12 12 (by omega) rfl (by rw [sg, cp, cm]; rfl) rfl
      | cons y l => cases y with
        | op g =>
          simp only [List.head?_cons, Option.some.injEq, Word.op.injEq] at sg cp cm
          by_cases a1 : g = "-"
          · subst a1; exact key 9 9 (by omega) rfl (by rw [sg]; rfl) rfl
          by_cases a2 : g = "+"
          · subst a2; exact key 9 9 (by omega) rfl (by rw [sg]; rfl) rfl
          by_cases a3 : g = "!"
          · subst a3; exact key 9 9 (by omega) rfl (by rw [sg]; rfl) rfl
          rw [if_neg a1, if_neg a2, if_neg a3] at sg
          have pick : exprAt (n + 1) gt eq 12 (.op "$" :: .op g :: l) = (if g = "-" ∨ g = "+" ∨ g = "!" then exprAt n gt false 9 (.op g :: l) else if g = "++" ∨ g = "--" then exprAt n gt false 11 (.op g :: l) else exprAt n gt false 12 (.op g :: l)).map (fun (e, l) => (.field e, l)) := rfl
          rw [if_neg (by simp [a1, a2, a3])] at pick
          by_cases a4 : g = "++" ∨ g = "--"
          · rw [if_pos a4] at pick
            exact key 11 11 (by omega) rfl (by rw [sg, cp, cm, if_neg (show ¬ (!((0 : UInt64) == 0)) = true by decide), if_pos (by simpa using a4)]) pick
          · rw [if_neg a4] at pick
            exact key 12 12 (by omega) rfl (by rw [sg, cp, cm, if_neg (show ¬ (!((0 : UInt64) == 0)) = true by decide), if_neg (by simpa using a4)]) pick
        | _ => exact key 12 12 (by omega) rfl (by rw [sg, cp, cm]; rfl) rfl
    · simp only [d, decide_false, Bool.not_false, Bool.true_and, Bool.false_eq_true, if_false]
      by_cases p : s = "("
      · subst p
        simp only [decide_true, Bool.not_true, Bool.false_eq_true, if_false, if_true]
        have sp : exprAt (n + 1) gt eq 12 (.op "(" :: l) = match argsAt n true l with
            | some ([e], .op ")" :: l) => some (if isLeft e then .paren e else e, l)
            | some (i, .op ")" :: .op "in" :: .name a :: l) => some (.isIn i a, l)
            | _ => none := by rfl
        have q : Parsed ws (IsArgs names h) t _ (valueAt n 2 1 0 0 0 (i + 3) w t) := L true _ l t nx rm
        refine Parsed.step q (fun e => by rw [sp, e]) fun es l1 e hs hl rm1 => ?_
        obtain ⟨cn, e0, es', q1, he⟩ := hs.count
        generalize valueAt n 2 1 0 0 0 (i + 3) w t = r at hs hl rm1 cn he ⊢
        have cl := closing W sh hl
        have c50 := hl.isOp W sh ")" 50 (by decide)
        have c1 : (bget r.t (r.k + 3) == 1) = decide (es' = []) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, cn, q1]; simp
        rw [bne] at cl; rw [cl, c50, c1]
        subst q1
        by_cases good : l1.head? = some (.op ")") ∧ es' = []
        · obtain ⟨g1, rfl⟩ := good
          obtain ⟨l1, rfl⟩ := headOp g1
          have : exprAt (n + 1) gt eq 12 (.op "(" :: l) = some (if isLeft e0 then .paren e0 else e0, l1) := by rw [sp, e]; rfl
          rw [if_neg (by simp), if_neg (by simp), isPlace_eq he, this]
          cases isLeft e0 with
          | true => rw [if_pos rfl]; exact Parsed.node rm1 (hl.word W sh).2 fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, _, nd, he.grow g hT⟩
          | false => rw [if_neg (by decide)]; exact Parsed.same rm1 he (hl.word W sh).2
        · have i6 : r.i + 3 + 3 = r.i + 6 := by rw [UInt64.add_assoc]; rfl
          have i7 : r.i + 6 + 1 = r.i + 7 := by rw [UInt64.add_assoc]; rfl
          have i9 : r.i + 6 + 3 = r.i + 9 := by rw [UInt64.add_assoc]; rfl
          -- the refusal
          have fail : (¬ ∃ a l2, l1 = .op ")" :: .op "in" :: .name a :: l2) → exprAt (n + 1) gt eq 12 (.op "(" :: l) = none := by
            intro no; rw [sp, e]; split
            · rename_i a; simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at a; exact absurd ⟨by rw [a.2]; rfl, a.1.2⟩ good
            · rename_i a; simp only [Option.some.injEq, Prod.mk.injEq] at a; exact absurd ⟨_, _, a.2⟩ no
            · rfl
          have bad : (!decide (l1.head? = some (.op ")")) || !decide (es' = [])) = true := by
            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; by_cases z : l1.head? = some (.op ")"); exact .inr fun y => good ⟨z, y⟩; exact .inl z
          by_cases c0 : l1.head? = some (.op ")")
          rotate_left
          · rw [if_neg (by simp [c0]), if_pos bad, fail (by rintro ⟨a, l2, z⟩; exact c0 (by rw [z]; rfl))]; exact Parsed.fail rm1
          obtain ⟨l1, rfl⟩ := headOp c0
          have ne : ¬ es' = [] := fun z => good ⟨rfl, z⟩
          have h2 := (hl.word W sh).2
          have oin := h2.isOp W sh "in" 24 (by decide)
          rw [oin]
          by_cases c2 : l1.head? = some (.op "in")
          rotate_left
          · rw [if_neg (by simp [c2]), if_pos bad, fail (by rintro ⟨a, l2, z⟩; cases z; exact c2 rfl)]; exact Parsed.fail rm1
          obtain ⟨l1, rfl⟩ := headOp c2
          have h3 := (h2.word W sh).2
          rw [i6] at h3
          cases h3.kind W sh with
          | name a l2 k1 k2 h4 =>
            rw [i7] at k2; rw [i9] at h4
            rw [k1, if_pos (by simp [ne])]
            have sp2 : exprAt (n + 1) gt eq 12 (.op "(" :: l) = some (.isIn (e0 :: es') a, l2) := by
              obtain ⟨e2, es2, rfl⟩ : ∃ x y, es' = x :: y := by cases es' with | nil => exact absurd rfl ne | cons x y => exact ⟨x, y, rfl⟩
              rw [sp, e]; rfl
            rw [sp2]; exact Parsed.node rm1 h4 fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, _, nd, k2, hs.1.grow g hT, by simp⟩
          | none d => rw [if_neg (by rw [d]; simp (decide := true)), if_pos bad, fail (by rintro ⟨a, l2, z⟩; cases z)]; exact Parsed.fail rm1
          | num _ _ d => rw [if_neg (by rw [d]; simp (decide := true)), if_pos bad, fail (by rintro ⟨a, l2, z⟩; cases z)]; exact Parsed.fail rm1
          | str _ _ d => rw [if_neg (by rw [d]; simp (decide := true)), if_pos bad, fail (by rintro ⟨a, l2, z⟩; cases z)]; exact Parsed.fail rm1
          | ere _ _ _ d => rw [if_neg (by rw [d]; simp (decide := true)), if_pos bad, fail (by rintro ⟨a, l2, z⟩; cases z)]; exact Parsed.fail rm1
          | fn _ _ d => rw [if_neg (by rw [d]; simp (decide := true)), if_pos bad, fail (by rintro ⟨a, l2, z⟩; cases z)]; exact Parsed.fail rm1
          | op _ _ d =>
            have : (bget w (r.i + 6) == 3) = false := by have k16 := (opCodes_ok _ d).1; simp only at k16; rw [beq_eq_false_iff_ne]; intro z; rw [z] at k16; exact absurd k16 (by decide)
            rw [if_neg (by rw [this]; simp), if_pos bad, fail (by rintro ⟨a, l2, z⟩; cases z)]; exact Parsed.fail rm1
      · simp only [p, decide_false, Bool.not_false, if_true]
        have : exprAt (n + 1) gt eq 12 (.op s :: l) = none := by rw [exprAt.eq_def]; dsimp only; split <;> simp_all
        rw [this]; exact Parsed.fail rm
/-- **values** -/
theorem value_eq (n : Nat) : GoodE names h w ws n ∧ GoodM names h w ws n ∧ GoodL names h w ws n := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ _ _ _ _ _ rm => Parsed.fail rm, fun _ _ _ _ _ _ _ _ _ _ _ _ rm _ => Parsed.fail rm, fun _ _ _ _ _ rm => Parsed.fail rm⟩
  | succ n ih =>
    obtain ⟨E, M, L⟩ := ih
    refine ⟨fun gt eq lv u i l t hl hu al rm => ?_, more_step W sh E M, list_step W sh E L⟩
    subst hu
    rcases (by omega : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 ∨ lv = 4 ∨ lv = 5 ∨ lv = 6 ∨ lv = 7 ∨ lv = 8 ∨ lv = 9 ∨ lv = 10 ∨ lv = 11 ∨ lv = 12) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact level_0 W sh E gt eq i l t al rm
    · exact level_row W sh E M gt eq 1 1 i l t (by decide) rfl (by decide) al rm
    · exact level_row W sh E M gt eq 2 2 i l t (by decide) rfl (by decide) al rm
    · exact level_row W sh E M gt eq 3 3 i l t (by decide) rfl (by decide) al rm
    · exact level_row W sh E M gt eq 4 4 i l t (by decide) rfl (by decide) al rm
    · exact level_5 W sh E gt eq i l t al rm
    · exact level_row W sh E M gt eq 6 6 i l t (by decide) rfl (by decide) al rm
    · exact level_row W sh E M gt eq 7 7 i l t (by decide) rfl (by decide) al rm
    · exact level_row W sh E M gt eq 8 8 i l t (by decide) rfl (by decide) al rm
    · exact level_9 W sh E gt eq i l t al rm
    · exact level_10 W sh E gt eq i l t al rm
    · exact level_11 W sh E gt eq i l t al rm
    · exact level_12 W sh E L gt eq i l t al rm
end
