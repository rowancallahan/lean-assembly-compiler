/- Nano/Lexer/SmlSound9: the code of the small forms (Nano/Lexer/Sml5.lean) against `SmlSpec`, part 9: the whole stage (`t545_sound`). -/
import Nano.Lexer.Sml5
import Nano.Lexer.SmlSound5
import Nano.Lexer.SmlSound8
namespace SmlSpec
open C DsSpec FunSpec CtrSpec
variable {t : Buf}

/-! ### `defn` keeps whole tokens -/
theorem upTo_tks {ks : List W} {L : List W} {d : Nat} (h : Tks L) : Tks (upTo ks L d).1 ∧ Tks (upTo ks L d).2 := by rw [upTo_app ks L d] at h; exact tks_app.1 h
theorem grp_tks {L ns A R : List W} (h : grp L = some (ns, A, R)) (hL : Tks L) : Tks ns ∧ Tks A ∧ Tks R := by
  rw [(grp_full h).1] at hL; simp only [List.cons_append, tks_cons, tks_app] at hL; exact ⟨hL.2.1.1, hL.2.1.2.2, hL.2.2.2⟩
theorem one_tk {c : UInt64} (c5 : c ≠ 5) (c14 : c ≠ 14) : TkW [c] := tkW_one c5 c14
theorem rep_tks {ns A : List W} (hA : Tks A) : Tks (ns.flatMap fun _ => A ++ [[17]]) := by
  intro a ha; simp only [List.mem_flatMap, List.mem_append, List.mem_singleton] at ha
  obtain ⟨_, _, h | rfl⟩ := ha
  · exact hA a h
  · exact one_tk (by decide) (by decide)
theorem arrows_tks : ∀ (f : Nat) (L : List W), Tks L → Tks (arrows f L)
  | 0, _, h => h
  | f + 1, L, h => by
    have rest : Tks (let (T, r) := upTo [[17]] L 0; match r with | [17] :: r' => T ++ [17] :: arrows f r' | _ => T ++ r) := by
      obtain ⟨h1, h2⟩ := upTo_tks (ks := [[17]]) (d := 0) h
      generalize upTo [[17]] L 0 = x at h1 h2
      obtain ⟨T, r⟩ := x; dsimp only at h1 h2 ⊢
      split
      · obtain ⟨a, b⟩ := tks_cons.1 h2; exact tks_app.2 ⟨h1, tks_cons.2 ⟨a, arrows_tks f _ b⟩⟩
      · exact tks_app.2 ⟨h1, h2⟩
    rw [arrows]
    split
    · rename_i ns T r e
      obtain ⟨h1, h2, h3⟩ := grp_tks e h
      exact tks_app.2 ⟨rep_tks h2, arrows_tks f r (tks_cons.1 h3).2⟩
    · exact rest
theorem groups_tks : ∀ (f : Nat) (L : List W), Tks L → (∀ p ∈ (groups f L).1, Tks p.1 ∧ Tks p.2) ∧ Tks (groups f L).2
  | 0, _, h => ⟨by simp [groups], h⟩
  | f + 1, L, h => by
    rw [groups]; cases e : grp L with
    | none => exact ⟨by simp, h⟩
    | some v =>
      obtain ⟨ns, T, r⟩ := v
      obtain ⟨h1, h2, h3⟩ := grp_tks e h
      obtain ⟨i1, i2⟩ := groups_tks f r h3
      refine ⟨fun p hp => ?_, i2⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨h1, h2⟩
      · exact i1 p hp
theorem clauses_tks {ns : List W} (hn : Tks ns) : ∀ (p : Bool) (L : List W) (d : Nat), Tks L → Tks (clauses ns p L d)
  | _, [], _, _ => tks_nil
  | p, a :: r, d, h => by
    obtain ⟨h1, h2⟩ := tks_cons.1 h
    have q : Tks (ns.flatMap fun n => [n, [15]]) := by
      intro a ha; simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
      obtain ⟨n, h3, rfl | rfl⟩ := ha
      · exact hn _ h3
      · exact one_tk (by decide) (by decide)
    rw [clauses]
    split
    · rw [List.cons_append]; exact tks_cons.2 ⟨h1, tks_app.2 ⟨q, clauses_tks hn _ r _ h2⟩⟩
    split
    · exact tks_cons.2 ⟨h1, clauses_tks hn _ r _ h2⟩
    split
    · exact h
    · exact tks_cons.2 ⟨h1, clauses_tks hn _ r _ h2⟩
theorem defn_tks {L : List W} (h : Tks L) : Tks (defn L) := by
  cases L with
  | nil => exact h
  | cons nm r =>
    obtain ⟨h1, h2⟩ := tks_cons.1 h
    obtain ⟨g1, g2⟩ := groups_tks r.length r h2
    rw [defn]
    generalize groups r.length r = x at g1 g2
    obtain ⟨gs, r1⟩ := x; dsimp only at g1 g2 ⊢
    split
    · rename_i r2
      obtain ⟨g3, g4⟩ := tks_cons.1 g2
      obtain ⟨u1, u2⟩ := upTo_tks (ks := [[18], [9]]) (d := 0) g4
      generalize upTo [[18], [9]] r2 0 = y at u1 u2
      obtain ⟨T, b⟩ := y; dsimp only at u1 u2 ⊢
      have a := arrows_tks T.length T u1
      split
      · simp only [List.cons_append, tks_cons, tks_app]
        refine ⟨h1, g3, ⟨?_, a⟩, clauses_tks ?_ _ _ _ u2⟩
        · intro z hz; simp only [List.mem_flatMap] at hz
          obtain ⟨⟨ns, A⟩, hp, n, hn, hz⟩ := hz
          exact rep_tks (ns := ns) (g1 _ hp).2 z (List.mem_flatMap.2 ⟨n, hn, hz⟩)
        · intro z hz; obtain ⟨p, hp, hz⟩ := List.mem_flatMap.1 hz; exact (g1 p hp).1 z hz
      · simp only [List.cons_append, tks_cons, tks_app]
        exact ⟨h1, ⟨fun z hz => h2 z (List.mem_of_mem_take hz), a⟩, u2⟩
    · exact h

/-! ### how long the parts can get -/
/-- the number of words -/
def sz (L : List W) : Nat := L.flatten.length
theorem sz_nil : sz [] = 0 := rfl
theorem sz_cons (a : W) (L : List W) : sz (a :: L) = a.length + sz L := by simp [sz]
theorem sz_app (A B : List W) : sz (A ++ B) = sz A + sz B := by simp [sz]
theorem nm_pos : ∀ {ns : List W}, (∀ a ∈ ns, isNm a = true) → ns.length ≤ sz ns
  | [], _ => by simp [sz]
  | a :: ns, h => by
    have h1 := nm_pos (ns := ns) (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have h2 : 1 ≤ a.length := by have := h a (by simp); cases a with | nil => simp [isNm] at this | cons => simp
    rw [sz_cons, List.length_cons]; omega
theorem rep_sz (A : List W) : ∀ ns : List W, sz (ns.flatMap fun _ => A ++ [[17]]) = ns.length * (sz A + 1)
  | [] => by simp [sz]
  | a :: ns => by rw [List.flatMap_cons, sz_app, rep_sz A ns, sz_app, List.length_cons, Nat.succ_mul]; simp [sz]; omega
theorem com_sz : ∀ ns : List W, sz (ns.flatMap fun n => [n, [15]]) = sz ns + ns.length
  | [] => by simp [sz]
  | a :: ns => by rw [List.flatMap_cons, sz_app, com_sz ns, sz_cons, sz_cons, sz_cons, sz_nil, List.length_cons]; simp; omega
theorem upTo_sz (ks : List W) (L : List W) (d : Nat) : sz (upTo ks L d).1 + sz (upTo ks L d).2 = sz L := by
  have := congrArg sz (upTo_app ks L d); rw [sz_app] at this; exact this.symm
theorem groups_sz (M : Nat) : ∀ (f : Nat) (L : List W), sz L ≤ M →
    sz ((groups f L).1.flatMap fun p => p.1.flatMap fun _ => p.2 ++ [[17]]) + sz (groups f L).2 * (M + 1) ≤ sz L * (M + 1) ∧
    sz ((groups f L).1.flatMap (·.1)) + ((groups f L).1.flatMap (·.1)).length + 2 * sz (groups f L).2 ≤ 2 * sz L
  | 0, L, _ => by simp [groups, sz]
  | f + 1, L, h => by
    rw [groups]; cases e : grp L with
    | none => simp [sz]
    | some v =>
      obtain ⟨ns, A, r⟩ := v
      obtain ⟨g1, g2⟩ := grp_full e
      have hn := nm_pos g2
      have hl : sz L = 1 + sz ns + 1 + sz A + 1 + sz r := by rw [g1]; simp only [List.cons_append, sz_cons, sz_app]; simp; omega
      obtain ⟨i1, i2⟩ := groups_sz M f r (by omega)
      dsimp only
      simp only [List.flatMap_cons, sz_app, rep_sz, List.length_append]
      have q : ns.length * (sz A + 1) ≤ sz ns * (M + 1) := Nat.mul_le_mul hn (by omega)
      have q2 : sz ns * (M + 1) + sz r * (M + 1) ≤ sz L * (M + 1) := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      exact ⟨by omega, by omega⟩
theorem clauses_sz (ns : List W) : ∀ (p : Bool) (L : List W) (d : Nat), sz (clauses ns p L d) ≤ sz L * (sz ns + ns.length + 1)
  | _, [], _ => by simp [clauses, sz]
  | p, a :: r, d => by
    have h1 : a.length ≤ a.length * (sz ns + ns.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : sz r ≤ sz r * (sz ns + ns.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [clauses, sz_cons, Nat.add_mul]
    split
    · rename_i c; rw [List.cons_append, sz_cons, sz_app, com_sz]
      have := clauses_sz ns true r d; rw [c.2]; simp only [List.length_singleton, Nat.one_mul]; omega
    split
    · rw [sz_cons]; have := clauses_sz ns false r d; omega
    split
    · rw [sz_cons]; omega
    · rw [sz_cons]; have := clauses_sz ns p r (if a = [6] ∨ a = [30] then d + 1 else if a = [7] ∨ a = [31] then d - 1 else d); omega
theorem defn_sz {L : List W} (h : sz L < 2 ^ 24) : sz (defn L) < 2 ^ 52 := by
  cases L with
  | nil => simp [defn, sz]
  | cons nm r =>
    rw [sz_cons] at h
    obtain ⟨g1, g2⟩ := groups_sz (sz r) r.length r (Nat.le_refl _)
    rw [defn]
    generalize groups r.length r = x at g1 g2
    obtain ⟨gs, r1⟩ := x; dsimp only at g1 g2 ⊢
    split
    · rename_i r2
      rw [sz_cons] at g1 g2; simp only [List.length_singleton] at g1 g2
      have u := upTo_sz [[18], [9]] r2 0
      generalize upTo [[18], [9]] r2 0 = y at u
      obtain ⟨T, b⟩ := y; dsimp only at u ⊢
      have a : sz (arrows T.length T) ≤ sz T * (sz T + 1) := arrows_len (sz T) T.length T (Nat.le_refl _)
      have a' : sz T * (sz T + 1) ≤ 2 ^ 24 * 2 ^ 24 := Nat.mul_le_mul (by omega) (by omega)
      have G : sz r * (sz r + 1) ≤ 2 ^ 24 * 2 ^ 24 := Nat.mul_le_mul (by omega) (by omega)
      split
      · have c := clauses_sz (gs.flatMap (·.1)) false b 0
        have c' : sz b * (sz (gs.flatMap (·.1)) + (gs.flatMap (·.1)).length + 1) ≤ 2 ^ 24 * 2 ^ 26 := Nat.mul_le_mul (by omega) (by omega)
        simp only [List.cons_append, sz_cons, sz_app, List.length_singleton]
        have g1' := Nat.le_trans (Nat.le_add_right _ _) g1
        omega
      · have t := congrArg sz (List.take_append_drop (r.length - r2.length) r); rw [sz_app] at t
        simp only [List.cons_append, sz_cons, sz_app]; omega
    · rw [sz_cons]; omega

theorem opnd_form {n : W} {L E R : List W} {x : W} (h : opnd n L = some (E, x, R)) : (E = [] ∧ L = x :: R) ∨ (x = n ∧ L = [6] :: E ++ [7] :: R) := by
  unfold opnd at h
  split at h
  · rename_i r
    have u := upTo_app [[8], [15]] r 0
    generalize upTo [[8], [15]] r 0 = y at h u
    obtain ⟨A, B⟩ := y; dsimp only at h u
    split at h
    · rename_i r2
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .inr ⟨rfl, by rw [u]; rfl⟩
    · cases h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .inl ⟨rfl, rfl⟩
    · cases h
  · cases h
theorem side_sz {n : W} (hn : n.length = 6) {L E R : List W} {x : W} (h : opnd n L = some (E, x, R)) {o : List W} (ho : sz o ≤ 5 * sz E) : sz (side n E o) + x.length + 5 * sz R ≤ 5 * sz L + 5 := by
  rcases opnd_form h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [side, ite_true, sz_nil, sz_cons]; omega
  · unfold side; split
    · simp only [List.cons_append, sz_cons, sz_app, sz_nil, List.length_singleton]; omega
    · simp only [List.cons_append, List.nil_append, sz_cons, sz_app, sz_nil, List.length_singleton]; omega
theorem fn_sz {a : W} (h : (OpSpec.fn a).isSome = true) : a.length = 8 := by
  unfold OpSpec.fn OpSpec.fns at h
  simp only [Option.isSome_map, List.find?_cons, List.find?_nil] at h
  split at h
  · rename_i e; rw [← beq_iff_eq.1 e]; rfl
  · split at h
    · rename_i e; rw [← beq_iff_eq.1 e]; rfl
    · cases h
theorem mm_sz : ∀ (f : Nat) (p : W) (L R : List W), mm f p L = some R → sz R ≤ 5 * sz L
  | 0, _, _, _, h => by simp [mm] at h
  | _ + 1, _, [], _, h => by simp only [mm, Option.some.injEq] at h; subst h; simp [sz]
  | f + 1, p, a :: r, R, h => by
    have pl : ∀ R, (mm f a r).map (a :: ·) = some R → sz R ≤ 5 * sz (a :: r) := by
      intro R h; obtain ⟨o, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := mm_sz f _ _ _ h1; rw [sz_cons, sz_cons]; omega
    rw [mm] at h
    split at h
    case isFalse => exact pl _ h
    rename_i c
    split at h
    case h_2 => exact pl _ h
    rename_i E1 x r1 h1
    split at h
    case h_2 => exact pl _ h
    rename_i E2 y r2 h2
    split at h
    case isTrue => exact pl _ h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨o1, k1, o2, k2, o, k3, rfl⟩ := h
    have s1 := side_sz (by rfl) h1 (mm_sz f _ _ _ k1)
    have s2 := side_sz (by rfl) h2 (mm_sz f _ _ _ k2)
    have s3 := mm_sz f _ _ _ k3
    have := fn_sz c.1
    simp only [List.cons_append, List.nil_append, sz_cons, sz_app, sz_nil, List.length_singleton]; omega

theorem tup_sz : ∀ {L w R : List W}, tup L = some (w, R) → sz L = sz w + w.length + sz R
  | [], _, _, h => by simp [tup] at h
  | [a], _, _, h => by simp [tup] at h
  | a :: b :: L, w, R, h => by
    rw [tup_cons] at h
    split at h
    · rename_i r heq
      split at h
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨w', r'⟩, h1, h2⟩ := h; simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
        have := tup_sz h1; rw [heq]; simp only [sz_cons, List.length_cons, List.length_nil]; omega
      · cases h
    · rename_i r heq
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rw [heq]; simp only [sz_cons, sz_nil, List.length_cons, List.length_nil]; omega
      · cases h
    · cases h
theorem lets_sz : ∀ w : List W, sz (lets w) ≤ sz w + 18 * w.length
  | a :: b :: c :: ns => by
    have := lets_sz (b :: c :: ns)
    rw [lets, sz_app, sz_cons a]; simp only [sz_cons, sz_nil, List.length_cons, List.length_nil, U, LET] at this ⊢; omega
  | [a, b] => by rw [lets]; simp only [sz_cons, sz_nil, List.length_cons, List.length_nil, U, LET]; omega
  | [a] => by simp [lets, sz]
  | [] => by simp [lets, sz]
theorem body_sz : ∀ (f : Nat) (L R : List W), body f L = some R → sz R ≤ 20 * sz L
  | 0, _, _, h => by simp [body] at h
  | _ + 1, [], _, h => by simp only [body, Option.some.injEq] at h; subst h; simp [sz]
  | f + 1, a :: L, R, h => by
    by_cases c : a = [2]
    case neg =>
      rw [body_plain c] at h; obtain ⟨o, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := body_sz f _ _ h1; rw [sz_cons, sz_cons]; omega
    subst c
    rw [body_let] at h
    split at h
    · rename_i r
      have pl : ∀ R, (body f r).map ([[LET], [6]] ++ ·) = some R → sz R ≤ 20 * sz ([2] :: [6] :: r) := by
        intro R h; obtain ⟨o, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := body_sz f _ _ h1; simp only [List.cons_append, List.nil_append, sz_cons, List.length_singleton]; omega
      split at h
      · rename_i a b c ns r1 ht
        have ht := tup_sz ht
        have u := upTo_sz [[13]] r1 0
        generalize upTo [[13]] r1 0 = y at h u
        obtain ⟨E, r2⟩ := y; dsimp only at h u
        split at h
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          rename_i c0
          obtain ⟨E', h1, S, h2, rfl⟩ := h
          have i1 := body_sz f _ _ h1; have i2 := body_sz f _ _ h2
          have l := lets_sz (b :: c :: ns)
          obtain ⟨r3, rfl⟩ : ∃ r3, r2 = [13] :: r3 := by
            cases r2 with
            | nil => simp at c0
            | cons x r3 => exact ⟨r3, by simpa using c0.1⟩
          rw [List.tail_cons] at i2
          simp only [List.cons_append, List.nil_append, sz_cons, sz_app, sz_nil, List.length_cons, List.length_nil, U] at ht u l ⊢; omega
        · cases h
      · exact pl _ h
    · rename_i c r _
      have u := upTo_sz [[13]] r 0
      generalize upTo [[13]] r 0 = y at h u
      obtain ⟨E, r2⟩ := y; dsimp only at h u
      split at h
      · split at h
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨E', h1, S, h2, rfl⟩ := h
          have i1 := body_sz f _ _ h1; have i2 := body_sz f _ _ h2
          simp only [List.cons_append, List.nil_append, sz_cons, sz_app, sz_nil, List.length_cons, List.length_nil] at u ⊢; omega
        · cases h
      · obtain ⟨o, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := body_sz f _ _ h1; simp only [List.cons_append, List.nil_append, sz_cons, List.length_singleton]; omega
    · obtain ⟨o, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := body_sz f _ _ h1; rw [sz_cons, sz_cons]; omega

/-! ### the stage -/
theorem t539_ok {d : Buf} (hd : d.length < 2 ^ 63) (h : ¬ (t539 d == 0) = true) : d.length < 16777216 := by
  unfold t539 at h
  by_cases y : bsize d < 16777216
  · have := UInt64.lt_iff_toNat_lt.1 y; rw [szN hd] at this; exact this
  · rw [ite_eq_right y] at h; exact absurd rfl h

theorem t541_ok {D : List W} (hD : Tks D) (hd : sz D < 2 ^ 60) {o : Buf} (ho : o.length < 2 ^ 60) (hne : t541 D.flatten o ≠ []) :
    ∃ M B, mm (D.length + 1) [] D = some M ∧ body (M.length + 1) M = some B ∧ t541 D.flatten o = o ++ B.flatten ∧ sz B ≤ 2 ^ 30 := by
  unfold t541 at hne ⊢
  by_cases c : (t539 D.flatten == 0) = true
  · rw [ite_eq_left c] at hne; exact absurd rfl hne
  rw [ite_eq_right c] at hne ⊢
  have T := t539_ok (by unfold sz at hd; omega) c
  have z := szN (w := D.flatten) (by omega)
  have e5 : ∀ e, bpush (bpush (bpush (bpush (bpush bnew 0) e) 0) 0) 0 = [0, e, 0, 0, 0] := fun e => rfl
  have e3 : ∀ e, bpush (bpush (bpush bnew 0) e) 0 = [0, e, 0] := fun e => rfl
  rw [e5] at hne ⊢
  by_cases m0 : t524 16777216 D.flatten 0 0 [0, bsize D.flatten, 0, 0, 0] 0 bnew = []
  · rw [m0] at hne; exact absurd rfl hne
  obtain ⟨M, m1, m2⟩ := t524_sound T (by omega) 16777216 bnew (tokIn_all hD T z) m0
  have hM := mm_tks _ _ _ _ m1 hD
  have m2 : t524 16777216 D.flatten 0 0 [0, bsize D.flatten, 0, 0, 0] 0 bnew = M.flatten := m2
  have ms := mm_sz _ _ _ _ m1
  rw [m2] at hne ⊢
  unfold t540 at hne ⊢
  by_cases c2 : (t539 M.flatten == 0) = true
  · rw [ite_eq_left c2] at hne; exact absurd rfl hne
  rw [ite_eq_right c2] at hne ⊢
  have T2 := t539_ok (d := M.flatten) (by unfold sz at ms hd; omega) c2
  have z2 := szN (w := M.flatten) (by omega)
  rw [e3] at hne ⊢
  obtain ⟨B, b1, b2⟩ := t519_sound T2 (by omega) 16777216 o (tokIn_all hM T2 z2) hne
  have bs := body_sz _ _ _ b1
  exact ⟨M, B, m1, b1, b2, by unfold sz at bs ⊢; omega⟩

theorem t542_ok (T : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) : ∀ (n f : Nat) (L : List W) (i : UInt64) (o : Buf), TokIn t e i L → Tks L → L.length < f → o.length + 2 ^ 31 * L.length < 2 ^ 60 →
    t542 n t e i o ≠ [] → ∃ R, go f L = some R ∧ t542 n t e i o = o ++ R.flatten ∧ sz R ≤ 2 ^ 31 * L.length
  | 0, _, _, _, _, _, _, _, _, h => absurd rfl h
  | n + 1, 0, _, _, _, _, _, h, _, _ => by omega
  | n + 1, f + 1, [], i, o, hi, _, _, _, _ => by
    have hi : i = e := hi
    subst hi; rw [t542, ite_eq_right (UInt64.lt_irrefl i)]; exact ⟨[], rfl, by simp, by simp [sz]⟩
  | n + 1, f + 1, a :: L, i, o, hi, ht, hf, ho, hne => by
    obtain ⟨ta, tl⟩ := tks_cons.1 ht
    have h1 := hi.2.2.2.2
    simp only [List.length_cons] at hf ho ⊢
    obtain ⟨d1, d2⟩ := t531_sound T 16777216 L (t0 t i) h1 (len_lt T h1 he)
    have Ls : sz L < 2 ^ 24 := by have := h1.pos he; unfold sz; omega
    rw [t542, ite_eq_left hi.lt] at hne ⊢; dsimp only at hne ⊢
    rw [go, span_eq]
    have ud := (List.takeWhile_append_dropWhile (p := notDecl) (l := L))
    generalize L.takeWhile notDecl = D at d1 ud ⊢
    generalize L.dropWhile notDecl = R at d2 ud ⊢
    generalize t531 16777216 t e (t0 t i) = u at d1 d2 hne ⊢
    have ul : D.length + R.length = L.length := by rw [← ud, List.length_append]
    have us : sz D + sz R = sz L := by rw [← ud, sz_app]
    have tD : Tks D := fun x hx => tl x (by rw [← ud]; exact List.mem_append_left _ hx)
    have tR : Tks R := fun x hx => tl x (by rw [← ud]; exact List.mem_append_right _ hx)
    have hu : u.toNat ≤ t.length := by have := d2.le; omega
    have la : a.length < 16777216 := by rw [hi.2.2.2.1, slice_len (by have := hi.2.1; omega) hi.2.2.1]; have := hi.2.2.1; omega
    rw [tok_cp T hi] at hne ⊢
    dsimp only
    have O : ¬ (bsize (t541 (if (bget t i == 1) = true then t512 t u (t0 t i) bnew else t6 16777216 t (t0 t i) u bnew) (o ++ a)) == 0) = true ∧
        t541 (if (bget t i == 1) = true then t512 t u (t0 t i) bnew else t6 16777216 t (t0 t i) u bnew) (o ++ a) ≠ [] := by
      have x : ¬ (bsize (t541 (if (bget t i == 1) = true then t512 t u (t0 t i) bnew else t6 16777216 t (t0 t i) u bnew) (o ++ a)) == 0) = true := fun x => by rw [ite_eq_left x] at hne; exact absurd rfl hne
      exact ⟨x, fun y => x (by rw [y]; rfl)⟩
    obtain ⟨O1, O2⟩ := O
    rw [ite_eq_right O1] at hne ⊢
    have X : (if (bget t i == 1) = true then t512 t u (t0 t i) bnew else t6 16777216 t (t0 t i) u bnew) = (if a = [1] then defn D else D).flatten ∨ (if (bget t i == 1) = true then t512 t u (t0 t i) bnew else t6 16777216 t (t0 t i) u bnew) = [] := by
      have o1 := hi.one T 1 (by decide) (by decide)
      by_cases c : bget t i = 1
      · rw [ite_eq_left (bT c), ite_eq_left (o1.2 c)]
        by_cases y : t512 t u (t0 t i) bnew = []
        · exact .inr y
        · exact .inl (t512_sound T hu bnew d1 y)
      · rw [ite_eq_right (by simpa using c), ite_eq_right (mt o1.1 c)]; exact .inl (cp T d1 hu bnew)
    rcases X with X | X
    case inr => rw [X] at O2; exact absurd rfl O2
    rw [X] at hne O2 ⊢
    have Y : Tks (if a = [1] then defn D else D) ∧ sz (if a = [1] then defn D else D) < 2 ^ 60 := by
      split
      · exact ⟨defn_tks tD, by have := defn_sz (L := D) (by omega); omega⟩
      · exact ⟨tD, by omega⟩
    generalize (if a = [1] then defn D else D) = D' at hne O2 Y ⊢
    obtain ⟨M, B, m1, m2, m3, m4⟩ := t541_ok Y.1 Y.2 (by rw [List.length_append]; omega) O2
    rw [m3] at hne ⊢
    obtain ⟨R', r1, r2, r3⟩ := t542_ok T he n f R u _ d2 tR (by omega) (by simp only [List.length_append]; unfold sz at m4; omega) hne
    refine ⟨a :: B ++ R', by rw [m1, Option.bind_some, m2, Option.bind_some, r1]; rfl, by rw [r2]; simp, ?_⟩
    rw [List.cons_append, sz_cons, sz_app]; omega

theorem ampK_sz : ∀ (L R : List W) (k : Bool), ampK k L = some R → sz R ≤ sz L := by
  intro L
  induction L with
  | nil => intro R k h; simp only [ampK, Option.some.injEq] at h; subst h; exact Nat.le_refl _
  | cons a L ih =>
    intro R k h
    simp only [ampK] at h
    split at h
    · split at h
      · have := ih _ _ h; rw [sz_cons]; omega
      · cases h
    · obtain ⟨o, h1, rfl⟩ := Option.map_eq_some_iff.1 h; have := ih _ _ h1; rw [sz_cons, sz_cons]; omega
/-- **the small forms: if `t545` gives anything, it is `sml` of the text** -/
theorem t545_sound (T : t.length < 16777216) {L : List W} (hL : Tks L) (ht : L.flatten = t) (hne : t545 t ≠ []) : sml t = some (t545 t) ∧ (t545 t).length < 16777216 := by
  subst ht
  have z := szN (w := L.flatten) (by omega)
  have hi := tokIn_all hL T (e := bsize L.flatten) z
  have hn := len_lt T hi (by omega)
  have ln : L.length ≤ L.flatten.length := by have := hi.le; omega
  unfold t545 at hne ⊢; dsimp only at hne ⊢
  by_cases c : (t539 (t544 (t500 16777216 L.flatten (bsize L.flatten) 0 0 bnew)) == 0) = true
  · rw [ite_eq_left c] at hne; exact absurd rfl hne
  rw [ite_eq_right c] at hne ⊢
  by_cases a0 : t500 16777216 L.flatten (bsize L.flatten) 0 0 bnew = []
  · rw [a0] at hne; exact absurd rfl hne
  obtain ⟨A, a1, a2⟩ := t500_sound T 16777216 L 0 0 bnew hi a0
  have a1 : ampK false L = some A := a1
  have tA := ampK_tks _ _ _ a1 hL
  have sA := ampK_sz _ _ _ a1
  have a2 : t500 16777216 L.flatten (bsize L.flatten) 0 0 bnew = A.flatten := a2
  rw [a2] at hne c ⊢
  have TA : A.flatten.length < 16777216 := by unfold sz at sA; omega
  unfold sml
  rw [toks_flat L _ hL (by omega), Option.bind_some, ← ampK_eq, a1, Option.bind_some]
  unfold t544 at hne c ⊢
  by_cases c1 : (t539 A.flatten == 0) = true
  · rw [ite_eq_left c1] at hne; exact absurd rfl hne
  rw [ite_eq_right c1] at hne c ⊢
  by_cases b0 : t537 A.flatten = []
  · rw [b0] at hne; exact absurd rfl hne
  obtain ⟨b1, b2, b3⟩ := t537_sound tA TA b0
  show (go ((tupled A).length + 1) (tupled A)).map List.flatten = _ ∧ _
  rw [b1] at hne c b3 ⊢
  generalize tupled A = D at hne c b2 b3 ⊢
  unfold t543 at hne c ⊢
  by_cases c2 : (t539 D.flatten == 0) = true
  · rw [ite_eq_left c2] at hne; exact absurd rfl hne
  rw [ite_eq_right c2] at hne c ⊢
  have TD := t539_ok (by omega) c2
  have zD := szN (w := D.flatten) (by omega)
  have iD := tokIn_all b2 TD zD
  have nD := len_lt TD iD (by omega)
  obtain ⟨R, r1, r2, r3⟩ := t542_ok TD (by omega) 16777216 (D.length + 1) D 0 bnew iD b2 (by omega) (by show 0 + _ < _; omega) hne
  have r2 : t542 16777216 D.flatten (bsize D.flatten) 0 bnew = R.flatten := r2
  rw [r2] at c ⊢
  exact ⟨by rw [r1]; rfl, t539_ok (by unfold sz at r3; omega) c⟩
end SmlSpec
