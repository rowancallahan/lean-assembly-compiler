/- Nano/Lexer/SmlLen: how long the parts of the small forms can get, so that the sizes the code tests are the real ones. -/
import Nano.Lexer.SmlSound5
namespace SmlSpec
open C DsSpec FunSpec CtrSpec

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
end SmlSpec
