/- Nano/Lexer/LstLen: how long the text can get in the list stage (`LstSpec.go`): fewer than 2^62 words, so the check of the length in `C.t309` sees the true length. -/
import Nano.Lexer.LstSound1
namespace LstSpec
open DsSpec FunSpec CtrSpec

theorem sp {ts a r : W} (h : splitTok ts = some (a, r)) : 1 ≤ a.length ∧ ts.length = a.length + r.length := by
  have e := congrArg List.length (splitTok_app h)
  rw [List.length_append] at e
  exact ⟨splitTok_len h, e⟩

theorem up_app (k : UInt64) : ∀ (f : Nat) (ts : W) (d : Nat) (w r : W), upto k f ts d = some (w, r) → ts = w ++ r
  | 0, _, _, _, _, h => by simp [upto] at h
  | f + 1, [], d, w, r, h => by simp only [upto, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | f + 1, x :: xs, d, w, r, h => by
    simp only [upto] at h
    obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    · obtain ⟨⟨w', r'⟩, h', h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [splitTok_app e, up_app k f _ _ _ _ h', List.append_assoc]
theorem up_len {k : UInt64} {f : Nat} {ts : W} {d : Nat} {w r : W} (h : upto k f ts d = some (w, r)) : ts.length = w.length + r.length := by
  rw [up_app k f ts d w r h, List.length_append]

theorem ident_ne : ∀ {l w r : W}, identTok l = some (w, r) → 1 ≤ w.length := by
  intro l w r h
  unfold identTok at h
  split at h
  · cases h; simp
  · obtain ⟨⟨w1, r1⟩, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; simp
  · cases h
theorem name_two {ts a r : W} (h : splitTok ts = some (a, r)) (h14 : a.head? = some 14) : 2 ≤ a.length := by
  cases ts with
  | nil => simp [splitTok] at h
  | cons k l =>
    simp only [splitTok] at h
    split at h
    · split at h
      · cases h; rename_i k5 _; simp at h14
      · cases h
    split at h
    · obtain ⟨⟨w, r'⟩, h1, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      have := ident_ne h1; simp only [List.length_cons]; omega
    · cases h; rename_i k14; simp at h14; exact absurd h14 k14
theorem body_len (ds : Defs) (x b t : W) (k : Nat) : ∀ (f : Nat) (q : List Nat) (ts w : W), body ds x b t k f q ts = some w → w.length ≤ 30 * ts.length
  | 0, _, _, _, h => by simp [body] at h
  | f + 1, q, ts, w, h => by
    unfold body at h
    split at h
    · cases h; simp
    obtain ⟨⟨a, r⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e1, e2⟩ := sp e
    have K : ∀ {q' : List Nat} {g : W → W} {n : Nat}, (∀ l, (g l).length = n + l.length) → n ≤ 30 * a.length → (body ds x b t k f q' r).map g = some w → w.length ≤ 30 * ts.length := by
      intro q' g n h1 h2 h3
      obtain ⟨w', h4, rfl⟩ := Option.map_eq_some_iff.1 h3
      have := body_len ds x b t k f q' r w' h4
      rw [h1]; omega
    dsimp only at h
    split at h
    · split at h
      · exact K (n := 30) (fun l => by simp [N, X, I, ONE]; omega) (by omega) h
      · split at h
        · cases h
        · exact K (n := 2 * a.length + 12) (fun l => by simp [ZERO]; omega) (by omega) h
    · split at h
      · split at h
        · exact K (n := 15) (fun l => by simp [X, I]; omega) (by omega) h
        · split at h
          · exact K (n := 23) (fun l => by simp [X, I]; omega) (by omega) h
          split at h
          · have : 2 ≤ a.length := name_two e (by assumption)
            exact K (n := 38) (fun l => by simp [N, X, I, ONE]; omega) (by omega) h
          split at h
          · cases h
          · split at h
            · exact K (n := a.length) (fun l => by simp) (by omega) h
            · obtain ⟨e', -, h⟩ := Option.bind_eq_some_iff.1 h
              split at h
              · cases h
              · exact K (n := a.length) (fun l => by simp) (by omega) h
      · exact K (n := a.length) (fun l => by simp) (by omega) h

theorem pre_len : ∀ (f : Nat) (ts : W), (pre f ts).2.length ≤ ts.length
  | 0, _ => by simp [pre]
  | f + 1, ts => by
    unfold pre
    split
    · rename_i a r h
      have := (sp h).2
      have := pre_len f r.tail
      split
      · simp only [List.length_tail] at *; omega
      · simp
    · simp

theorem lpat_len {ts r : W} {p : W × W} (h : lpat ts = some (p, r)) : r.length ≤ ts.length := by
  unfold lpat at h
  split at h
  · cases h; simp
  · obtain ⟨⟨b, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · cases h
    obtain ⟨⟨c, r2⟩, e', h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · cases h
      have := (sp e).2; have := (sp e').2; simp only [List.length_tail] at *; omega
    · cases h

theorem clause_len {ds : Defs} {x : W} {eq : Bool} {j k : Nat} {ts w : W} {z : Bool} (h : clause ds x eq j k ts = some (w, z)) : w.length ≤ 60 * ts.length + 30 := by
  unfold clause at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨⟨b, t⟩, r⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  have e1 := lpat_len e
  have e2 := pre_len (ts.length + 1) ts
  dsimp only at h
  split at h
  · cases h
  obtain ⟨w1, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w2, h2, h⟩ := Option.map_eq_some_iff.1 h
  have l1 := body_len _ _ _ _ _ _ _ _ _ h1
  have l2 := body_len _ _ _ _ _ _ _ _ _ h2
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  have m1 : (if b = [] then ZERO else N ++ [10] ++ ONE).length ≤ 16 := by split <;> simp [ZERO, N, ONE]
  have m2 : (if eq = true then [15] ++ X ++ [15] ++ I else []).length ≤ 14 := by split <;> simp [X, I]
  simp only [List.length_append] at *
  omega

theorem both_len {ds : Defs} {x : W} {eq : Bool} {j k : Nat} {ts w : W} (h : both ds x eq j k ts = some w) : w.length ≤ 120 * ts.length + 61 := by
  unfold both at h
  obtain ⟨⟨u, r⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  have := up_len e
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨w1, z1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨w2, z2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · cases h
  cases h
  have := clause_len h1; have := clause_len h2
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_tail] at *; omega

theorem lty_len {z : UInt64} {ts T : W} (h : lty z ts = some T) : T.length ≤ 2 := by
  unfold lty at h; split at h
  · cases h; simp
  · split at h
    · cases h; simp
    · cases h
theorem sl_len (ts : W) (k : Nat) : (sl ts k).length ≤ ts.length := by simp [sl]
theorem bnds_len (T : W) : (bnds T).length = 29 + T.length := by simp [bnds, N, X, I]; omega
theorem mat_len : mat.length = 30 := by decide
theorem arrs_len : ∀ (j : Nat) (ts u : W), arrs j ts = some u → u.length ≤ ts.length
  | 0, ts, u, h => by cases h; simp
  | j + 1, ts, u, h => by
    unfold arrs at h
    obtain ⟨⟨a, r⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    have := up_len e
    dsimp only at h
    split at h
    · have := arrs_len j _ _ h; simp only [List.length_tail] at *; omega
    · cases h
theorem grp_len (x : W) (k : Nat) : ∀ (f : Nat) (ts g : W) (M : Nat), ts.length ≤ M → g.length ≤ M → (grp x k f ts g).length ≤ M
  | 0, _, _, _, _, h => h
  | f + 1, ts, g, M, h1, h2 => by
    unfold grp
    split
    · exact h2
    split
    · rename_i a r h
      have := (sp h).2
      refine grp_len x k f _ _ M (by omega) ?_
      split
      · exact h1
      · exact h2
    · exact h2

theorem eqn_len {ds : Defs} {nm ts c b w : W} {j k i M : Nat} (h1 : ts.length ≤ M) (h2 : c.length ≤ M) (h3 : b.length ≤ M) (h : eqn ds nm ts c b j k = some (w, i)) : w.length ≤ 160 * M + 200 := by
  unfold eqn at h
  obtain ⟨u, e1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨T, e2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨v0, v⟩, e3, h⟩ := Option.bind_eq_some_iff.1 h
  have l1 := arrs_len _ _ _ e1
  have l2 := lty_len e2
  simp only [List.length_tail] at l1
  dsimp only at h
  split at h
  · cases h
  split at h
  · obtain ⟨w', e4, h⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    have l3 := both_len e4
    have l4 := sl_len ts c.length
    have l5 := sl_len (u.drop (T.length + 1)) b.length
    simp only [List.length_append, bnds_len, mat_len, List.length_tail, List.length_drop, List.length_cons, List.length_nil] at *
    omega
  split at h
  · cases h
  · obtain ⟨w', e4, h⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    have l3 := both_len e4
    have l4 := sl_len ts u.length
    have l5 := sl_len (u.drop T.length) b.length
    simp only [List.length_append, List.length_tail, List.length_drop, List.length_cons, List.length_nil] at *
    omega

theorem mtc_len {ds : Defs} {nm ts e x b w : W} {k i M : Nat} (h1 : ts.length ≤ M) (_h3 : b.length ≤ M) (h : mtc ds nm ts e x b k = some (w, i)) : w.length ≤ 160 * M + 200 := by
  unfold mtc at h
  split at h
  · cases h
  dsimp only at h
  have g1 := grp_len x e.length (ts.length + 1) ts [] M h1 (by simp)
  generalize grp x e.length (ts.length + 1) ts [] = g at *
  obtain ⟨T, e2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w1, e3, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w', e4, h⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
  have l2 := lty_len e2
  have l3 := both_len e4
  have l4 := sl_len ts g.length
  have l5 := body_len _ _ _ _ _ _ _ _ _ e3
  simp only [List.length_append, bnds_len, mat_len, List.length_drop] at *
  omega

theorem scr_len {e x b : W} (h : scr e = some (x, b)) : b.length ≤ e.length := by
  unfold scr at h
  split at h
  · cases h
  obtain ⟨⟨m, r⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨y, r1⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨z, r2⟩, e3, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · cases h
  cases h
  have := (sp e1).2; have := (sp e2).2; have := (sp e3).2
  simp only [List.length_tail] at *; omega

theorem form_len {ds : Defs} {nm ts w : W} {k i M : Nat} (h1 : ts.length ≤ M) (h : form ds nm ts k = some (some (w, i))) : w.length ≤ 160 * M + 200 := by
  unfold form at h
  obtain ⟨⟨u1, e⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨u2, c⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, e3, h⟩ := Option.bind_eq_some_iff.1 h
  have l1 := up_len e1
  have l2 := up_len e2
  have l3 : b.length ≤ M := by
    split at e3
    · obtain ⟨⟨u3, b'⟩, e4, rfl⟩ := Option.map_eq_some_iff.1 e3
      have := up_len e4; simp only [List.length_tail] at *; omega
    · cases e3; simp
  dsimp only at h
  split at h
  · split at h
    · obtain ⟨⟨w', i'⟩, h, z⟩ := Option.map_eq_some_iff.1 h
      cases z; exact eqn_len h1 (by omega) l3 h
    · cases h
  · split at h
    · rename_i x b' q
      split at q
      · cases q
      have := scr_len q
      split at h
      · obtain ⟨⟨w', i'⟩, h, z⟩ := Option.map_eq_some_iff.1 h
        cases z; exact mtc_len h1 (by omega) h
      · cases h
    · cases h

theorem go_len (M : Nat) : ∀ (f : Nat) (ds : Defs) (ts w : W), ts.length ≤ M → go f ds ts = some w → w.length ≤ f * (170 * M + 210)
  | 0, _, _, _, _, h => by simp [go] at h
  | f + 1, ds, ts, w, h1, h => by
    rw [Nat.succ_mul]
    unfold go at h
    split at h
    · cases h; simp
    split at h
    · obtain ⟨⟨nm, r⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨u, r'⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨o, e3, h⟩ := Option.bind_eq_some_iff.1 h
      have l1 := (sp e1).2
      have l2 := up_len e2
      simp only [List.length_tail] at l1
      split at h
      · rename_i w1 j
        obtain ⟨w2, h', rfl⟩ := Option.map_eq_some_iff.1 h
        have := form_len (M := M) (by omega) e3
        have := go_len M f _ _ _ (by omega) h'
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · obtain ⟨w1, e4, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨w2, h', rfl⟩ := Option.map_eq_some_iff.1 h
        have := body_len _ _ _ _ _ _ _ _ _ e4
        have := go_len M f _ _ _ (by omega) h'
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · obtain ⟨⟨u, r'⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨w1, e4, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨w2, h', rfl⟩ := Option.map_eq_some_iff.1 h
      have l2 := up_len e2
      have := body_len _ _ _ _ _ _ _ _ _ e4
      have := go_len M f _ _ _ (by omega) h'
      simp only [List.length_append]; omega

end LstSpec
