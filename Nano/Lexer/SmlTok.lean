/- Nano/Lexer/SmlTok: every token of the output of the small forms is a token of the input, or one of a few fixed ones (`sml_all`), for any property `P` of tokens; `@&` is gone.
So the output is a text that the later stages can read (DsTok). -/
import Nano.Lexer.SmlSound8
import Nano.Lexer.SmlLen
namespace SmlSpec
open DsSpec FunSpec

def All (P : W → Prop) (L : List W) : Prop := ∀ a ∈ L, P a
/-- the tokens that the stage writes itself -/
structure Own (P : W → Prop) : Prop where
  ks : ∀ k ∈ ([2, 6, 7, 8, 9, 13, 15, 17, 18, 19, 37, 38, 100, 101, 105, 106, 113] : List UInt64), P [k]
  nm : ∀ a ∈ [U, M1, M2, FA, FB, OP, PT, PY, PZ], P a
  tn : ∀ k, P (tn k)
variable {P : W → Prop}
theorem all_nil : All P [] := by simp [All]
theorem all_cons {a : W} {L : List W} : All P (a :: L) ↔ P a ∧ All P L := by simp [All]
theorem all_app {A B : List W} : All P (A ++ B) ↔ All P A ∧ All P B := by simp only [All, List.mem_append, or_imp, forall_and]
theorem all_upTo {ks : List W} {L : List W} {d : Nat} (h : All P L) : All P (upTo ks L d).1 ∧ All P (upTo ks L d).2 := by rw [upTo_app ks L d] at h; exact all_app.1 h

theorem amp_all : ∀ (L R : List W) (k : Bool), ampK k L = some R → All (fun a => P a ∨ a = [67]) L → All P R := by
  intro L
  induction L with
  | nil => intro R k h _; simp only [ampK, Option.some.injEq] at h; subst h; exact all_nil
  | cons a L ih =>
    intro R k h hL
    obtain ⟨h1, h2⟩ := all_cons.1 hL
    simp only [ampK] at h
    split at h
    · split at h
      · exact ih _ _ h h2
      · cases h
    · rename_i c
      obtain ⟨o, h3, rfl⟩ := Option.map_eq_some_iff.1 h
      exact all_cons.2 ⟨h1.resolve_right c, ih _ _ h3 h2⟩

/-! ### defn -/
theorem grp_all {L ns A R : List W} (h : grp L = some (ns, A, R)) (hL : All P L) : All P ns ∧ All P A ∧ All P R := by
  rw [(grp_full h).1] at hL; simp only [List.cons_append, all_cons, all_app] at hL; exact ⟨hL.2.1.1, hL.2.1.2.2, hL.2.2.2⟩
theorem rep_all (K : Own P) {ns A : List W} (hA : All P A) : All P (ns.flatMap fun _ => A ++ [[17]]) := by
  intro a ha; simp only [List.mem_flatMap, List.mem_append, List.mem_singleton] at ha
  obtain ⟨_, _, h | rfl⟩ := ha
  · exact hA a h
  · exact K.ks 17 (by decide)
theorem arrows_all (K : Own P) : ∀ (f : Nat) (L : List W), All P L → All P (arrows f L)
  | 0, _, h => h
  | f + 1, L, h => by
    have rest : All P (let (T, r) := upTo [[17]] L 0; match r with | [17] :: r' => T ++ [17] :: arrows f r' | _ => T ++ r) := by
      obtain ⟨h1, h2⟩ := all_upTo (ks := [[17]]) (d := 0) h
      generalize upTo [[17]] L 0 = x at h1 h2
      obtain ⟨T, r⟩ := x; dsimp only at h1 h2 ⊢
      split
      · obtain ⟨a, b⟩ := all_cons.1 h2; exact all_app.2 ⟨h1, all_cons.2 ⟨a, arrows_all K f _ b⟩⟩
      · exact all_app.2 ⟨h1, h2⟩
    rw [arrows]
    split
    · rename_i ns T r e
      obtain ⟨h1, h2, h3⟩ := grp_all e h
      exact all_app.2 ⟨rep_all K h2, arrows_all K f r (all_cons.1 h3).2⟩
    · exact rest
theorem groups_all : ∀ (f : Nat) (L : List W), All P L → (∀ p ∈ (groups f L).1, All P p.1 ∧ All P p.2) ∧ All P (groups f L).2
  | 0, _, h => ⟨by simp [groups], h⟩
  | f + 1, L, h => by
    rw [groups]; cases e : grp L with
    | none => exact ⟨by simp, h⟩
    | some v =>
      obtain ⟨ns, T, r⟩ := v
      obtain ⟨h1, h2, h3⟩ := grp_all e h
      obtain ⟨i1, i2⟩ := groups_all f r h3
      refine ⟨fun p hp => ?_, i2⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨h1, h2⟩
      · exact i1 p hp
theorem clauses_all (K : Own P) {ns : List W} (hn : All P ns) : ∀ (p : Bool) (L : List W) (d : Nat), All P L → All P (clauses ns p L d)
  | _, [], _, _ => all_nil
  | p, a :: r, d, h => by
    obtain ⟨h1, h2⟩ := all_cons.1 h
    have q : All P (ns.flatMap fun n => [n, [15]]) := by
      intro a ha; simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
      obtain ⟨n, h3, rfl | rfl⟩ := ha
      · exact hn _ h3
      · exact K.ks 15 (by decide)
    rw [clauses]
    split
    · rw [List.cons_append]; exact all_cons.2 ⟨h1, all_app.2 ⟨q, clauses_all K hn _ r _ h2⟩⟩
    split
    · exact all_cons.2 ⟨h1, clauses_all K hn _ r _ h2⟩
    split
    · exact h
    · exact all_cons.2 ⟨h1, clauses_all K hn _ r _ h2⟩
theorem defn_all (K : Own P) {L : List W} (h : All P L) : All P (defn L) := by
  cases L with
  | nil => exact h
  | cons nm r =>
    obtain ⟨h1, h2⟩ := all_cons.1 h
    obtain ⟨g1, g2⟩ := groups_all r.length r h2
    rw [defn]
    generalize groups r.length r = x at g1 g2
    obtain ⟨gs, r1⟩ := x; dsimp only at g1 g2 ⊢
    split
    · rename_i r2
      obtain ⟨g3, g4⟩ := all_cons.1 g2
      obtain ⟨u1, u2⟩ := all_upTo (ks := [[18], [9]]) (d := 0) g4
      generalize upTo [[18], [9]] r2 0 = y at u1 u2
      obtain ⟨T, b⟩ := y; dsimp only at u1 u2 ⊢
      have a := arrows_all K T.length T u1
      split
      · simp only [List.cons_append, all_cons, all_app]
        refine ⟨h1, g3, ⟨?_, a⟩, clauses_all K ?_ _ _ _ u2⟩
        · intro z hz; simp only [List.mem_flatMap] at hz
          obtain ⟨⟨ns, A⟩, hp, n, hn, hz⟩ := hz
          exact rep_all K (ns := ns) (g1 _ hp).2 z (List.mem_flatMap.2 ⟨n, hn, hz⟩)
        · intro z hz; obtain ⟨p, hp, hz⟩ := List.mem_flatMap.1 hz; exact (g1 p hp).1 z hz
      · simp only [List.cons_append, all_cons, all_app]
        exact ⟨h1, ⟨fun z hz => h2 z (List.mem_of_mem_take hz), a⟩, u2⟩
    · exact h

/-! ### min and max -/
theorem opnd_all {n : W} {L E R : List W} {x : W} (h : opnd n L = some (E, x, R)) (hn : P n) (hL : All P L) : All P E ∧ P x ∧ All P R := by
  rcases opnd_form h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨all_nil, all_cons.1 hL⟩
  · simp only [List.cons_append, all_cons, all_app] at hL; exact ⟨hL.2.1, hn, hL.2.2.2⟩
theorem side_all (K : Own P) {n : W} (hn : P n) (E : List W) {o : List W} (h : All P o) : All P (side n E o) := by
  unfold side; split
  · exact all_nil
  · simp only [List.cons_append, List.nil_append, all_cons, all_app]; exact ⟨K.ks 2 (by decide), hn, K.ks 9 (by decide), h, K.ks 13 (by decide), all_nil⟩
theorem mm_all (K : Own P) : ∀ (f : Nat) (p : W) (L R : List W), mm f p L = some R → All P L → All P R
  | 0, _, _, _, h, _ => by simp [mm] at h
  | _ + 1, _, [], _, h, _ => by simp only [mm, Option.some.injEq] at h; subst h; exact all_nil
  | f + 1, p, a :: r, R, h, hL => by
    obtain ⟨ha, hr⟩ := all_cons.1 hL
    have pl : ∀ R, (mm f a r).map (a :: ·) = some R → All P R := by
      intro R h; obtain ⟨o, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact all_cons.2 ⟨ha, mm_all K f _ _ _ h1 hr⟩
    rw [mm] at h
    split at h
    case isFalse => exact pl _ h
    split at h
    case h_2 => exact pl _ h
    rename_i E1 x r1 h1
    obtain ⟨p1, p2, p3⟩ := opnd_all h1 (K.nm M1 (by simp)) hr
    split at h
    case h_2 => exact pl _ h
    rename_i E2 y r2 h2
    obtain ⟨q1, q2, q3⟩ := opnd_all h2 (K.nm M2 (by simp)) p3
    split at h
    case isTrue => exact pl _ h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨o1, k1, o2, k2, o, k3, rfl⟩ := h
    simp only [List.cons_append, List.nil_append, all_cons, all_app]
    exact ⟨K.ks 6 (by decide), ⟨⟨side_all K (K.nm M1 (by simp)) _ (mm_all K f _ _ _ k1 p1), side_all K (K.nm M2 (by simp)) _ (mm_all K f _ _ _ k2 q1)⟩, ha, p2, q2, K.ks 7 (by decide), all_nil⟩, mm_all K f _ _ _ k3 q3⟩

/-! ### lets -/
theorem tup_all : ∀ {L w R : List W}, tup L = some (w, R) → All P L → All P w ∧ All P R
  | [], _, _, h, _ => by simp [tup] at h
  | [a], _, _, h, _ => by simp [tup] at h
  | a :: b :: L, w, R, h, hL => by
    obtain ⟨h1, h2⟩ := all_cons.1 hL
    rw [tup_cons] at h
    split at h
    · rename_i r heq
      split at h
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨w', r'⟩, h3, h4⟩ := h; simp only [Prod.mk.injEq] at h4; obtain ⟨rfl, rfl⟩ := h4
        rw [heq] at h2
        obtain ⟨i1, i2⟩ := tup_all h3 (all_cons.1 h2).2
        exact ⟨all_cons.2 ⟨h1, i1⟩, i2⟩
      · cases h
    · rename_i r heq
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [heq] at h2; exact ⟨all_cons.2 ⟨h1, all_nil⟩, (all_cons.1 h2).2⟩
      · cases h
    · cases h
theorem lets_all (K : Own P) : ∀ w : List W, All P w → All P (lets w)
  | a :: b :: c :: ns, h => by
    obtain ⟨h1, h2⟩ := all_cons.1 h
    rw [lets]; simp only [List.cons_append, List.nil_append, all_cons]
    exact ⟨K.ks 2 (by decide), K.ks 6 (by decide), h1, K.ks 15 (by decide), K.nm U (by simp), K.ks 7 (by decide), K.ks 9 (by decide), K.nm U (by simp), K.ks 13 (by decide), lets_all K _ h2⟩
  | [a, b], h => by
    rw [lets]; simp only [all_cons] at h ⊢
    exact ⟨K.ks 2 (by decide), K.ks 6 (by decide), h.1, K.ks 15 (by decide), h.2.1, K.ks 7 (by decide), K.ks 9 (by decide), K.nm U (by simp), K.ks 13 (by decide), all_nil⟩
  | [a], _ => by simp [lets, All]
  | [], _ => by simp [lets, All]
theorem body_all (K : Own P) : ∀ (f : Nat) (L R : List W), body f L = some R → All P L → All P R
  | 0, _, _, h, _ => by simp [body] at h
  | _ + 1, [], _, h, _ => by simp only [body, Option.some.injEq] at h; subst h; exact all_nil
  | f + 1, a :: L, R, h, hL => by
    obtain ⟨ha, hr⟩ := all_cons.1 hL
    by_cases c : a = [2]
    case neg =>
      rw [body_plain c] at h; obtain ⟨o, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact all_cons.2 ⟨ha, body_all K f _ _ h1 hr⟩
    subst c
    rw [body_let] at h
    split at h
    · rename_i r
      obtain ⟨h6, hr⟩ := all_cons.1 hr
      have pl : ∀ R, (body f r).map ([[LET], [6]] ++ ·) = some R → All P R := by
        intro R h; obtain ⟨o, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        exact all_cons.2 ⟨ha, all_cons.2 ⟨h6, body_all K f _ _ h1 hr⟩⟩
      split at h
      · rename_i a b c ns r1 ht
        obtain ⟨t1, t2⟩ := tup_all ht hr
        obtain ⟨t3, t4⟩ := all_cons.1 t1
        have u := all_upTo (ks := [[13]]) (d := 0) (all_cons.1 t2).2
        generalize upTo [[13]] r1 0 = y at h u
        obtain ⟨E, r2⟩ := y; dsimp only at h u
        split at h
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨E', h1, S, h2, rfl⟩ := h
          have i1 := body_all K f _ _ h1 u.1; have i2 := body_all K f _ _ h2 (fun x hx => u.2 x (List.mem_of_mem_tail hx))
          have l := lets_all K _ t4
          simp only [List.cons_append, List.nil_append, all_cons, all_app]
          exact ⟨ha, h6, t3, K.ks 15 (by decide), K.nm U (by simp), K.ks 7 (by decide), K.ks 9 (by decide), ⟨⟨i1, K.ks 13 (by decide), all_nil⟩, l⟩, i2⟩
        · cases h
      · exact pl _ h
    · rename_i c r _
      obtain ⟨hc, hr⟩ := all_cons.1 hr
      obtain ⟨h9, hr⟩ := all_cons.1 hr
      have u := all_upTo (ks := [[13]]) (d := 0) hr
      generalize upTo [[13]] r 0 = y at h u
      obtain ⟨E, r2⟩ := y; dsimp only at h u
      split at h
      · split at h
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨E', h1, S, h2, rfl⟩ := h
          simp only [List.cons_append, List.nil_append, all_cons, all_app]
          exact ⟨ha, hc, K.ks 8 (by decide), K.ks 113 (by decide), h9, body_all K f _ _ h1 u.1, body_all K f _ _ h2 u.2⟩
        · cases h
      · obtain ⟨o, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        exact all_cons.2 ⟨ha, all_cons.2 ⟨hc, all_cons.2 ⟨h9, body_all K f _ _ h1 hr⟩⟩⟩
    · obtain ⟨o, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact all_cons.2 ⟨ha, body_all K f _ _ h1 hr⟩

/-! ### tuple types -/
def AllT (P : W → Prop) (t : Tab) : Prop := ∀ p ∈ t, All P p.1 ∧ All P p.2
theorem ty_all (K : Own P) : ∀ (f : Nat) (c : Bool) (t : Tab) (L A : List W) (t' : Tab) (R : List W), ty f c t L = some (A, t', R) → All P L → AllT P t → All P A ∧ AllT P t' ∧ All P R
  | 0, _, _, _, _, _, _, h, _, _ => by simp [ty] at h
  | f + 1, true, t, L, A, t', R, h, hL, ht => by
    rw [ty] at h
    obtain ⟨⟨A0, t0, r0⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a1, a2, a3⟩ := ty_all K f false t L _ _ _ h1 hL ht
    dsimp only at h
    split at h
    · rename_i r
      obtain ⟨⟨B, t2, r2⟩, h2, h⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨b1, b2, b3⟩ := ty_all K f true t0 _ _ _ _ h2 (all_cons.1 a3).2 a2
      dsimp only at h
      split at h
      · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨all_cons.2 ⟨K.tn _, all_nil⟩, b2, b3⟩
      · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨all_cons.2 ⟨K.tn _, all_nil⟩, fun p hp => ?_, b3⟩
        rcases List.mem_append.1 hp with hp | hp
        · exact b2 p hp
        · rw [List.mem_singleton.1 hp]; exact ⟨a1, b1⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨a1, a2, a3⟩
  | f + 1, false, t, L, A, t', R, h, hL, ht => by
    rw [ty.eq_def] at h; dsimp only at h
    split at h
    · obtain ⟨⟨A0, t0, r0⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a1, a2, a3⟩ := ty_all K f true t _ _ _ _ h1 (all_cons.1 hL).2 ht
      dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨a1, a2, (all_cons.1 a3).2⟩
      · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨all_cons.2 ⟨K.ks 37 (by decide), all_cons.2 ⟨K.ks 38 (by decide), all_nil⟩⟩, ht, (all_cons.1 (all_cons.1 hL).2).2⟩
    · rename_i a r _ _
      obtain ⟨ha, hr⟩ := all_cons.1 hL
      split at h
      · split at h
        · cases h
        · obtain ⟨⟨A0, t0, r0⟩, h1, h⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨a1, a2, a3⟩ := ty_all K f false t _ _ _ _ h1 hr ht
          simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨all_cons.2 ⟨K.nm OP (by simp), ?_⟩, a2, a3⟩
          split
          · exact a1
          · exact all_app.2 ⟨all_app.2 ⟨all_cons.2 ⟨K.ks 6 (by decide), all_nil⟩, a1⟩, all_cons.2 ⟨K.ks 7 (by decide), all_nil⟩⟩
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨all_cons.2 ⟨ha, all_nil⟩, ht, hr⟩
        · cases h
    · cases h
theorem tys_all (K : Own P) : ∀ (f : Nat) (t : Tab) (L : List W), All P L → AllT P t → All P (tys f t L).1 ∧ AllT P (tys f t L).2
  | 0, _, _, h, ht => ⟨h, ht⟩
  | _ + 1, _, [], h, ht => ⟨h, ht⟩
  | f + 1, t, a :: r, h, ht => by
    obtain ⟨ha, hr⟩ := all_cons.1 h
    have i := tys_all K f t r hr ht
    rw [tys]; split
    · split
      · rename_i A t1 r1 h1
        obtain ⟨a1, a2, a3⟩ := ty_all K _ _ _ _ _ _ _ h1 hr ht
        have i := tys_all K f t1 r1 a3 a2
        exact ⟨all_cons.2 ⟨ha, all_app.2 ⟨a1, i.1⟩⟩, i.2⟩
      · exact ⟨all_cons.2 ⟨ha, i.1⟩, i.2⟩
    · exact ⟨all_cons.2 ⟨ha, i.1⟩, i.2⟩
theorem strs_all (K : Own P) {T : Tab} (h : AllT P T) (i : Nat) : All P (strs T i) := by
  intro a ha
  unfold strs at ha
  simp only [List.mem_flatMap] at ha
  obtain ⟨⟨⟨A, B⟩, k⟩, h1, h2⟩ := ha
  have h3 := h _ (List.fst_mem_of_mem_zipIdx (List.mem_of_mem_drop h1))
  have : All P ([[105], tn k, [106], FA, [8]] ++ A ++ [FB, [8]] ++ B) := by
    simp only [all_app, all_cons]
    exact ⟨⟨⟨⟨K.ks 105 (by decide), K.tn k, K.ks 106 (by decide), K.nm FA (by simp), K.ks 8 (by decide), all_nil⟩, h3.1⟩, K.nm FB (by simp), K.ks 8 (by decide), all_nil⟩, h3.2⟩
  exact this a h2
theorem spl_all {L : List W} (h : All P L) : All P (L.span (!DECL.contains ·)).1 ∧ All P (L.span (!DECL.contains ·)).2 := by
  rw [span_eq]; rw [← List.takeWhile_append_dropWhile (p := notDecl) (l := L)] at h; exact all_app.1 h
theorem tups_all (K : Own P) : ∀ (f : Nat) (t : Tab) (L : List W), All P L → AllT P t → All P (tups f t L)
  | 0, _, _, h, _ => h
  | _ + 1, _, [], _, _ => all_nil
  | f + 1, t, a :: r, h, ht => by
    obtain ⟨ha, hr⟩ := all_cons.1 h
    obtain ⟨s1, s2⟩ := spl_all hr
    have i := tys_all K ((r.span (!DECL.contains ·)).1.length + 1) t _ s1 ht
    rw [tups]; exact all_app.2 ⟨all_app.2 ⟨strs_all K i.2 _, all_cons.2 ⟨ha, i.1⟩⟩, tups_all K f _ _ s2 i.2⟩

/-! ### the stage -/
theorem go_all (K : Own P) : ∀ (f : Nat) (L R : List W), go f L = some R → All P L → All P R
  | 0, _, _, h, _ => by simp [go] at h
  | _ + 1, [], _, h, _ => by simp only [go, Option.some.injEq] at h; subst h; exact all_nil
  | f + 1, a :: r, R, h, hL => by
    obtain ⟨ha, hr⟩ := all_cons.1 hL
    obtain ⟨s1, s2⟩ := spl_all hr
    rw [go] at h
    generalize r.span (!DECL.contains ·) = x at h s1 s2
    obtain ⟨d, r'⟩ := x; dsimp only at h s1 s2
    obtain ⟨M, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨B, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨o, h3, rfl⟩ := Option.map_eq_some_iff.1 h
    have hd : All P (if a = [1] then defn d else d) := by split; exact defn_all K s1; exact s1
    exact all_cons.2 ⟨ha, all_app.2 ⟨body_all K _ _ _ h2 (mm_all K _ _ _ _ h1 hd), go_all K f _ _ h3 s2⟩⟩
theorem parts_all (K : Own P) : ∀ ns : List W, All P ns → All P (parts ns)
  | a :: b :: r, h => by
    obtain ⟨h1, h2⟩ := all_cons.1 h
    rw [parts]; simp only [List.cons_append, List.nil_append, all_cons]
    exact ⟨K.ks 2 (by decide), h1, K.ks 9 (by decide), K.nm PY (by simp), K.ks 13 (by decide), K.ks 2 (by decide), K.nm PT (by simp), K.ks 9 (by decide), K.nm PZ (by simp), K.ks 13 (by decide), parts_all K _ h2⟩
  | [a], h => by
    rw [parts]; simp only [all_cons] at h ⊢
    exact ⟨K.ks 2 (by decide), h.1, K.ks 9 (by decide), K.nm PT (by simp), K.ks 13 (by decide), all_nil⟩
  | [], _ => all_nil
theorem prs_all (K : Own P) : ∀ (f : Nat) (st : List Fr) (L R : List W), prs f st L = some R → All P L → (∀ ns, .lt ns ∈ st → All P ns) → All P R
  | 0, _, _, _, h, _, _ => by simp [prs] at h
  | f + 1, st, [], R, h, _, _ => by
    rw [prs.eq_def] at h; dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact all_nil
    · cases h
  | f + 1, st, a :: r, R, h, hL, hs => by
    obtain ⟨ta, tr⟩ := all_cons.1 hL
    have pl : ∀ (A : List W) (st' : List Fr) (r' : List W) (R : List W), (prs f st' r').map (A ++ ·) = some R → All P A → All P r' → (∀ ns, .lt ns ∈ st' → All P ns) → All P R := by
      intro A st' r' R h h0 h1 h2; obtain ⟨o, h3, rfl⟩ := Option.map_eq_some_iff.1 h
      exact all_app.2 ⟨h0, prs_all K f _ _ _ h3 h1 h2⟩
    have A1 : All P [a] := all_cons.2 ⟨ta, all_nil⟩
    have br : ∀ n, ∀ ns, Fr.lt ns ∈ Fr.br n :: st → All P ns := fun n ns h => hs ns (by simpa using h)
    have O : All P [[100], FA, [9]] := by simp only [all_cons]; exact ⟨K.ks 100 (by decide), K.nm FA (by simp), K.ks 9 (by decide), all_nil⟩
    have N : All P [[15], FB, [9]] := by simp only [all_cons]; exact ⟨K.ks 15 (by decide), K.nm FB (by simp), K.ks 9 (by decide), all_nil⟩
    rw [prs.eq_def] at h; dsimp only at h
    have tail : ∀ {w r' : List W}, tup r.tail = some (w, r') → All P w ∧ All P r' := fun h => tup_all h (fun x hx => tr x (List.mem_of_mem_tail hx))
    split at h
    · split at h
      · exact pl _ _ _ _ h O tr (br _)
      · exact pl [a] _ _ _ h A1 tr (br _)
    split at h
    · exact pl [a] _ _ _ h A1 tr (br _)
    split at h
    · split at h
      · rename_i n st
        have hs' : ∀ ns, Fr.lt ns ∈ st → All P ns := fun ns h => hs ns (List.mem_cons_of_mem _ h)
        split at h
        · exact pl [a] _ _ _ h A1 tr hs'
        split at h
        · exact pl _ _ _ _ h (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact K.ks 101 (by decide)) tr hs'
        · cases h
      · cases h
    split at h
    · split at h
      · rename_i n st
        have hs' : ∀ m ns, Fr.lt ns ∈ Fr.br m :: st → All P ns := fun m ns h => hs ns (by simp only [List.mem_cons, reduceCtorEq, false_or] at h ⊢; exact h)
        split at h
        · exact pl _ _ _ _ h (all_app.2 ⟨N, O⟩) tr (hs' _)
        · exact pl _ _ _ _ h N tr (hs' _)
      · exact pl [a] _ _ _ h A1 tr hs
    split at h
    · split at h
      · rename_i ns st
        exact pl ([13] :: parts ns) _ _ _ h (all_cons.2 ⟨K.ks 13 (by decide), parts_all K _ (hs ns (by simp))⟩) tr (fun ns h => hs ns (List.mem_cons_of_mem _ h))
      · exact pl [a] _ _ _ h A1 tr hs
    split at h
    · split at h
      · cases h
      split at h
      · rename_i r1 _
        split at h
        · rename_i x y ns r2 ht
          obtain ⟨t1, t3⟩ := tail ht
          have t2 := (all_cons.1 t3).2
          split at h
          · cases h
          split at h
          · refine pl _ _ _ _ h ?_ (fun x hx => t2 x (List.mem_of_mem_tail hx)) (br _)
            obtain ⟨q1, q2⟩ := all_cons.1 t1
            simp only [all_cons]
            exact ⟨K.ks 2 (by decide), K.ks 6 (by decide), q1, K.ks 15 (by decide), (all_cons.1 q2).1, K.ks 7 (by decide), K.ks 9 (by decide), K.ks 6 (by decide), all_nil⟩
          · refine pl _ _ _ _ h ?_ t2 ?_
            · simp only [all_cons]; exact ⟨K.ks 2 (by decide), K.nm PT (by simp), K.ks 9 (by decide), all_nil⟩
            · intro ns' h'
              simp only [List.mem_cons, Fr.lt.injEq] at h'
              rcases h' with rfl | h'
              · exact t1
              · exact hs _ h'
        · cases h
      · exact pl [a] _ _ _ h A1 tr hs
    split at h
    · split at h
      · rename_i r1 _
        split at h
        · rename_i x y ns r2 ht
          obtain ⟨t1, t3⟩ := tail ht
          have t2 := (all_cons.1 t3).2
          split at h
          · refine pl _ _ _ _ h ?_ t2 hs
            simp only [all_app, all_cons]; exact ⟨⟨K.ks 18 (by decide), K.nm PT (by simp), K.ks 19 (by decide), all_nil⟩, parts_all K _ t1⟩
          · cases h
        · exact pl [a] _ _ _ h A1 tr hs
      · exact pl [a] _ _ _ h A1 tr hs
    exact pl [a] _ _ _ h A1 tr hs
/-- **the output: tokens of the input and the stage's own, and no `@&`** -/
theorem sml_all (K : Own P) {L : List W} (hT : Tks L) (hL : All (fun a => P a ∨ a = [67]) L) {o : W} (h : sml L.flatten = some o) : ∃ R, o = R.flatten ∧ All P R := by
  have ln : L.length ≤ L.flatten.length := by
    clear hL h; induction L with
    | nil => simp
    | cons a L ih =>
      obtain ⟨h1, h2⟩ := tks_cons.1 hT
      have := List.length_pos_iff.2 (tkW_ne h1); have := ih h2; simp at *; omega
  unfold sml at h
  rw [toks_flat L _ hT (by omega), Option.bind_some, ← ampK_eq] at h
  obtain ⟨A, h1, h⟩ := Option.bind_eq_some_iff.1 h
  have hA := amp_all _ _ _ h1 hL
  split at h
  · obtain ⟨G, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨R, h3, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨R, rfl, prs_all K _ _ _ _ h3 (go_all K _ _ _ h2 (tups_all K _ _ _ hA (by simp [AllT]))) (by simp)⟩
  · obtain ⟨R, h2, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨R, rfl, go_all K _ _ _ h2 hA⟩
end SmlSpec
