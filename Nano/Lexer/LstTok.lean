/- Nano/Lexer/LstTok: the list stage gives whole tokens (`lst_tokWF`). -/
import Nano.Lexer.DsTok
import Nano.Lexer.LstTop
namespace LstSpec
open DsSpec FunSpec CtrSpec NanoMain

/-- a part of a token buffer -/
def FragG (a : W) : Prop := ∀ r, TokLG r → TokLG (a ++ r)
theorem fg_nil : FragG [] := fun _ h => h
theorem fg_app {a b : W} (ha : FragG a) (hb : FragG b) : FragG (a ++ b) := fun r h => by
  rw [List.append_assoc]; exact ha _ (hb _ h)
theorem fg_kws : ∀ (l : W), (∀ k ∈ l, k ≠ 5 ∧ k ≠ 14 ∧ dsTag k.toNat = true) → FragG l
  | [], _ => fg_nil
  | k :: l, h => fun r hr =>
    have hk := h k (by simp)
    TokLQ.kw k hk.1 hk.2.1 hk.2.2 (fg_kws l (fun x hx => h x (by simp [hx])) r hr)
theorem fg_N : FragG N := fun _ h => TokLQ.id [37, 110] (by decide) (by decide) h
theorem fg_X : FragG X := fun _ h => TokLQ.id [37, 120] (by decide) (by decide) h
theorem fg_I : FragG I := fun _ h => TokLQ.id [37, 105] (by decide) (by decide) h
theorem fg_nm (c : UInt64) (h : NmB [37, c]) : FragG [14, 1, 37, 1, c, 0] := fun _ hr => TokLQ.id [37, c] (by simp) h hr
theorem fg_ZERO : FragG ZERO := fun _ h => TokLQ.num [0, 0, 0, 0, 0, 0, 0, 0] rfl (by decide) h
theorem fg_ONE : FragG ONE := fun _ h => TokLQ.num [1, 0, 0, 0, 0, 0, 0, 0] rfl (by decide) h
theorem fg_MATCH : FragG MATCH := fun _ h => TokLQ.id [109, 97, 116, 99, 104] (by decide) (by decide) h
theorem fg_WITH : FragG WITH := fun _ h => TokLQ.id [119, 105, 116, 104] (by decide) (by decide) h

/-- `s` is what is left of `ts` after some tokens -/
inductive Suf : W → W → Prop
  | refl (ts : W) : Suf ts ts
  | step {ts a r s : W} : splitTok ts = some (a, r) → Suf r s → Suf ts s

theorem Suf.trans {a b c : W} (h : Suf a b) (h2 : Suf b c) : Suf a c := by
  induction h with
  | refl => exact h2
  | step e _ ih => exact .step e (ih h2)
theorem Suf.len {a b : W} (h : Suf a b) : b.length ≤ a.length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step e _ ih => have := (sp e).2; omega
/-- the parts of a text that start at a token stand one after the other -/
theorem Suf.cmp {ts a b : W} (h : Suf ts a) (h2 : Suf ts b) (hl : b.length ≤ a.length) : Suf a b := by
  induction h with
  | refl => exact h2
  | @step ts x r s e hs ih =>
    cases h2 with
    | refl => have := (sp e); have := hs.len; omega
    | step e' h' => rw [e] at e'; cases e'; exact ih h' hl
theorem Suf.tok {ts a : W} (h : Suf ts a) (ht : TokLG ts) : TokLG a ∧ ∃ w, ts = w ++ a ∧ FragG w := by
  induction h with
  | refl => exact ⟨ht, [], rfl, fg_nil⟩
  | step e _ ih =>
    obtain ⟨h1, h2⟩ := splitQ ht e
    obtain ⟨g1, w, g2, g3⟩ := ih h1
    exact ⟨g1, _ ++ w, by rw [splitTok_app e]; simp [g2], fg_app h2 g3⟩
theorem Suf.one {ts : W} {k : UInt64} (h : ts.head? = some k) (h5 : k ≠ 5) (h14 : k ≠ 14) : Suf ts ts.tail := by
  cases ts with
  | nil => simp at h
  | cons x l => simp at h; subst h; exact .step (a := [x]) (by simp [splitTok, h5, h14]) (.refl _)

/-- the words between two parts are whole tokens -/
theorem sl_fg {ts a b : W} (ht : TokLG ts) (ha : Suf ts a) (hb : Suf ts b) : FragG (sl a b.length) := by
  unfold sl
  by_cases hl : b.length ≤ a.length
  · obtain ⟨-, w, e, hw⟩ := (ha.cmp hb hl).tok (ha.tok ht).1
    rw [e]; simpa using hw
  · rw [Nat.sub_eq_zero_of_le (by omega), List.take_zero]; exact fg_nil

theorem upto_suf (k : UInt64) : ∀ (f : Nat) (ts : W) (d : Nat) (w r : W), upto k f ts d = some (w, r) → Suf ts r
  | 0, _, _, _, _, h => by simp [upto] at h
  | f + 1, [], d, w, r, h => by simp only [upto, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .refl _
  | f + 1, x :: xs, d, w, r, h => by
    simp only [upto] at h
    obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .refl _
    · obtain ⟨⟨w', r'⟩, h', h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .step e (upto_suf k f _ _ _ _ h')

theorem body_tok (ds : Defs) (x b t : W) (k : Nat) : ∀ (f : Nat) (q : List Nat) (ts w : W), TokLG ts → body ds x b t k f q ts = some w → FragG w
  | 0, _, _, _, _, h => by simp [body] at h
  | f + 1, q, ts, w, ht, h => by
    unfold body at h
    split at h
    · cases h; exact fg_nil
    obtain ⟨⟨a, r⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hr, ha⟩ := splitQ ht e
    have ha : FragG a := ha
    have K : ∀ {q' : List Nat} {g : W → W}, (∀ l, FragG l → FragG (g l)) → (body ds x b t k f q' r).map g = some w → FragG w := by
      intro q' g h1 h3
      obtain ⟨w', h4, rfl⟩ := Option.map_eq_some_iff.1 h3
      exact h1 _ (body_tok ds x b t k f q' r w' hr h4)
    have k6 : FragG [6] := fg_kws _ (by decide)
    have k7 : FragG [7] := fg_kws _ (by decide)
    dsimp only at h
    split at h
    · split at h
      · exact K (fun l hl => fg_app (fg_app (fg_app (fg_app (fg_app (fg_app (fg_app fg_N fg_X) k6) fg_I) (fg_kws _ (by decide))) fg_ONE) k7) hl) h
      · split at h
        · cases h
        · exact K (fun l hl => fg_app (fg_app (fg_app (fg_app (fg_app (fg_kws _ (by decide)) ha) k7) ha) fg_ZERO) hl) h
    · split at h
      · split at h
        · exact K (fun l hl => fg_app (fg_app (fg_app (fg_app (fg_kws _ (by decide)) fg_X) fg_I) k7) hl) h
        · split at h
          · exact K (fun l hl => fg_app (fg_app (fg_app (fg_app (fg_app (fg_app k6 (fg_nm 98 (by decide))) (fg_kws [6, 40] (by decide))) fg_X) fg_I) (fg_kws [7, 7] (by decide))) hl) h
          split at h
          · exact K (fun l hl => fg_app (fg_app (fg_app (fg_app (fg_app (fg_app (fg_app (fg_app (fg_app k6 (fg_nm 114 (by decide))) fg_N) fg_X) k6) fg_I) (fg_kws [10] (by decide))) fg_ONE) (fg_kws [7, 7] (by decide))) hl) h
          split at h
          · cases h
          · split at h
            · exact K (fun l hl => fg_app ha hl) h
            · obtain ⟨e', -, h⟩ := Option.bind_eq_some_iff.1 h
              split at h
              · cases h
              · exact K (fun l hl => fg_app ha hl) h
      · exact K (fun l hl => fg_app ha hl) h

theorem pre_suf : ∀ (f : Nat) (ts : W), Suf ts (pre f ts).2
  | 0, _ => .refl _
  | f + 1, ts => by
    unfold pre
    split
    · rename_i a r h
      split
      · rename_i c; exact .step h ((Suf.one c.2 (by decide) (by decide)).trans (pre_suf f r.tail))
      · exact .refl _
    · exact .refl _

theorem lpat_suf {ts r : W} {p : W × W} (h : lpat ts = some (p, r)) : Suf ts r := by
  unfold lpat at h
  split at h
  · rename_i c
    cases h
    match ts, c with
    | x :: y :: l, c =>
      simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at c
      obtain ⟨rfl, rfl⟩ := c
      exact (Suf.one (ts := 30 :: 31 :: l) rfl (by decide) (by decide)).trans (Suf.one (ts := 31 :: l) rfl (by decide) (by decide))
  · obtain ⟨⟨b, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · cases h
    rename_i hc
    obtain ⟨⟨c, r2⟩, e', h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · cases h
      exact .step e ((Suf.one (k := CONS) (by simpa using hc) (by decide) (by decide)).trans (.step e' (.refl _)))
    · cases h

theorem clause_tok {ds : Defs} {x : W} {eq : Bool} {j k : Nat} {ts w : W} {z : Bool} (ht : TokLG ts) (h : clause ds x eq j k ts = some (w, z)) : FragG w := by
  unfold clause at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨⟨b, t⟩, r⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  have hr := (((pre_suf (ts.length + 1) ts).trans (lpat_suf e)).tok ht).1
  dsimp only at h
  split at h
  · cases h
  obtain ⟨w1, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w2, h2, h⟩ := Option.map_eq_some_iff.1 h
  have l1 := body_tok _ _ _ _ _ _ _ _ _ ht h1
  have l2 := body_tok _ _ _ _ _ _ _ _ _ hr h2
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  have k15 : FragG [15] := fg_kws _ (by decide)
  refine fg_app (fg_app (fg_app l1 ?_) ?_) l2
  · split
    · exact fg_ZERO
    · exact fg_app (fg_app fg_N (fg_kws _ (by decide))) fg_ONE
  · split
    · exact fg_app (fg_app (fg_app k15 fg_X) k15) fg_I
    · exact fg_nil

theorem both_tok {ds : Defs} {x : W} {eq : Bool} {j k : Nat} {ts w : W} (ht : TokLG ts) (h : both ds x eq j k ts = some w) : FragG w := by
  unfold both at h
  obtain ⟨⟨u, r⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · cases h
  rename_i hh
  have hr := (((upto_suf _ _ _ _ _ _ e).trans (Suf.one (k := 18) (by simpa using hh) (by decide) (by decide))).tok ht).1
  obtain ⟨⟨w1, z1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨w2, z2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · cases h
  cases h
  exact fg_app (fg_app (clause_tok ht h1) (fg_kws _ (by decide))) (clause_tok hr h2)

/-- a list type is one or two words, and the word `z` comes after it -/
theorem lty_suf {z : UInt64} {ts T : W} (z5 : z ≠ 5) (z14 : z ≠ 14) (h : lty z ts = some T) : FragG T ∧ Suf ts (ts.drop T.length) ∧ Suf ts (ts.drop (T.length + 1)) := by
  unfold lty at h
  have o1 : ∀ (k : UInt64) (l : W), k ≠ 5 → k ≠ 14 → Suf (k :: l) l := fun k l h5 h14 => Suf.one (ts := k :: l) rfl h5 h14
  split at h
  · rename_i c; cases h
    match ts, c with
    | a :: b :: d :: l, c =>
      simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at c
      obtain ⟨rfl, rfl, rfl⟩ := c
      have s2 := (o1 37 (38 :: d :: l) (by decide) (by decide)).trans (o1 38 (d :: l) (by decide) (by decide))
      exact ⟨fg_kws _ (by decide), s2, s2.trans (o1 d l z5 z14)⟩
    | [], c => simp at c
    | [_], c => simp at c
    | [_, _], c => simp at c
  · split at h
    · rename_i c; cases h
      match ts, c with
      | a :: b :: l, c =>
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at c
        obtain ⟨rfl, rfl⟩ := c
        have s1 := o1 4 (b :: l) (by decide) (by decide)
        exact ⟨fg_kws _ (by decide), s1, s1.trans (o1 b l z5 z14)⟩
      | [], c => simp at c
      | [_], c => simp at c
    · cases h

theorem bnds_tok {T : W} (hT : FragG T) : FragG (bnds T) := by
  unfold bnds
  exact fg_app (fg_app (fg_app (fg_app (fg_app (fg_app (fg_app (fg_app (fg_kws _ (by decide)) fg_N) (fg_kws _ (by decide))) fg_X) (fg_kws _ (by decide))) hT) (fg_kws _ (by decide))) fg_I) (fg_kws _ (by decide))
theorem mat_tok : FragG mat := fg_app (fg_app (fg_app (fg_app (fg_kws _ (by decide)) fg_MATCH) fg_N) fg_WITH) (fg_kws _ (by decide))

theorem arrs_suf : ∀ (j : Nat) (ts u : W), arrs j ts = some u → Suf ts u
  | 0, ts, u, h => by cases h; exact .refl _
  | j + 1, ts, u, h => by
    unfold arrs at h
    obtain ⟨⟨a, r⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · rename_i c; exact (upto_suf _ _ _ _ _ _ e).trans ((Suf.one c (by decide) (by decide)).trans (arrs_suf j _ _ h))
    · cases h

theorem eqn_tok {ds : Defs} {nm ts c b w : W} {j k i : Nat} (ht : TokLG ts) (hc : Suf ts c) (hc' : Suf ts c.tail) (hb : Suf ts b) (hb' : Suf ts b.tail) (h : eqn ds nm ts c b j k = some (w, i)) : FragG w := by
  unfold eqn at h
  obtain ⟨u, e1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨T, e2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨v0, v⟩, e3, h⟩ := Option.bind_eq_some_iff.1 h
  have hu := hc'.trans (arrs_suf _ _ _ e1)
  obtain ⟨hT, t1, t2⟩ := lty_suf (by decide) (by decide) e2
  dsimp only at h
  split at h
  · cases h
  split at h
  · obtain ⟨w', e4, h⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact fg_app (fg_app (fg_app (fg_app (fg_app (sl_fg ht (.refl _) hc) (bnds_tok hT)) (fg_kws _ (by decide))) (sl_fg ht (hu.trans t2) hb)) mat_tok) (both_tok (hb'.tok ht).1 e4)
  split at h
  · cases h
  · obtain ⟨w', e4, h⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact fg_app (fg_app (fg_app (fg_app (fg_app (fg_app (sl_fg ht (.refl _) hu) (fg_kws _ (by decide))) hT) (fg_kws _ (by decide))) (sl_fg ht (hu.trans t1) hb)) (fg_kws _ (by decide))) (both_tok (hb'.tok ht).1 e4)

/-- the last group is one, or there is none -/
theorem grp_suf (x : W) (k : Nat) : ∀ (f : Nat) (ts g : W) (P : W → Prop), P g → (∀ s r, Suf ts s → splitTok s = some ([6], r) → (x ++ [8]).isPrefixOf r = true → P s) → P (grp x k f ts g)
  | 0, _, _, _, h, _ => h
  | f + 1, ts, g, P, h, hs => by
    unfold grp
    split
    · exact h
    split
    · rename_i a r e
      refine grp_suf x k f _ _ P ?_ (fun s r' h1 h2 h3 => hs s r' (.step e h1) h2 h3)
      split
      · rename_i c; obtain ⟨rfl, c2, -⟩ := c; exact hs ts r (.refl _) e c2
      · exact h
    · exact h

theorem mtc_tok {ds : Defs} {nm ts e x b w : W} {k i : Nat} (ht : TokLG ts) (hx : ∃ m : W, x = 14 :: m.flatMap (fun c => [1, c]) ++ [0]) (hb : TokLG b) (h : mtc ds nm ts e x b k = some (w, i)) : FragG w := by
  unfold mtc at h
  split at h
  · cases h
  dsimp only at h
  have G := grp_suf x e.length (ts.length + 1) ts [] (fun g => g = [] ∨ (Suf ts g ∧ Suf g (g.drop (x.length + 2)))) (.inl rfl) (fun s r h1 h2 h3 => .inr ⟨h1, by
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨r', hr⟩ := List.isPrefixOf_iff_prefix.1 h3
    have es := splitTok_app h2
    refine .step h2 (.step (a := 14 :: m.flatMap (fun c => [1, c]) ++ [0]) (r := 8 :: r') ?_ ?_)
    · rw [← hr]
      simp only [List.cons_append, List.append_assoc, List.nil_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat, Option.map_some]
    · have : s.drop ((14 :: m.flatMap (fun c => [1, c]) ++ [0]).length + 2) = r' := by
        rw [es, ← hr, show ([6] : W) ++ ((14 :: m.flatMap (fun c => [1, c]) ++ [0]) ++ [8] ++ r') = ([6] ++ (14 :: m.flatMap (fun c => [1, c]) ++ [0]) ++ [8]) ++ r' by simp]
        exact List.drop_left' (by simp)
      rw [this]; exact Suf.one (ts := 8 :: r') rfl (by decide) (by decide)⟩)
  generalize grp x e.length (ts.length + 1) ts [] = g at *
  obtain ⟨T, e2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w1, e3, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w', e4, h⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
  rcases G with rfl | ⟨g1, g2⟩
  · simp [lty] at e2
  obtain ⟨hT, -, t2⟩ := lty_suf (by decide) (by decide) e2
  rw [List.drop_drop, show x.length + 2 + (T.length + 1) = x.length + T.length + 3 by omega] at t2
  exact fg_app (fg_app (fg_app (fg_app (sl_fg ht (.refl _) g1) (bnds_tok hT)) (body_tok _ _ _ _ _ _ _ _ _ ((g1.trans (g2.trans t2)).tok ht).1 e3)) mat_tok) (both_tok hb e4)

theorem nameG {ts a r : W} (ht : TokLG ts) (h : splitTok ts = some (a, r)) (h14 : a.head? = some 14) : ∃ m : W, a = 14 :: m.flatMap (fun c => [1, c]) ++ [0] := by
  cases ht with
  | nil => simp [splitTok] at h
  | id nm hn hb _ =>
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat,
      Option.map_some] at h; cases h
    exact ⟨nm, by simp⟩
  | num bs h8 _ _ =>
    simp only [List.cons_append, splitTok, ite_true] at h; split at h
    · cases h; simp at h14
    · cases h
  | kw t h5 hf => simp only [splitTok, h5, hf, ite_false] at h; cases h; simp at h14; exact absurd h14 hf
  | pp t hk => rcases hk with rfl | rfl <;> (simp [splitTok] at h; obtain ⟨rfl, -⟩ := h; simp at h14)
  | op t ho => cases ho
  | cn => simp [splitTok] at h; obtain ⟨rfl, -⟩ := h; simp at h14
  | cm t l u =>
    have n5 : t ≠ 5 := by rintro rfl; exact absurd l (by decide)
    have n14 : t ≠ 14 := by rintro rfl; exact absurd l (by decide)
    simp only [splitTok, n5, n14, ite_false] at h; cases h; simp at h14; exact absurd h14 n14
  | fn t _ l u =>
    have n5 : t ≠ 5 := by rintro rfl; exact absurd l (by decide)
    have n14 : t ≠ 14 := by rintro rfl; exact absurd l (by decide)
    simp only [splitTok, n5, n14, ite_false] at h; cases h; simp at h14; exact absurd h14 n14

theorem scr_tok {e x b : W} (ht : TokLG e) (h : scr e = some (x, b)) : (∃ m : W, x = 14 :: m.flatMap (fun c => [1, c]) ++ [0]) ∧ TokLG b := by
  unfold scr at h
  split at h
  · cases h
  rename_i c9
  have h1 := ((Suf.one (k := 9) (by simpa using c9) (by decide) (by decide)).tok ht).1
  obtain ⟨⟨m, r⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨y, r1⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨z, r2⟩, e3, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · cases h
  rename_i c
  simp only [not_or, Decidable.not_not] at c
  cases h
  have t1 := (splitQ h1 e1).1
  have t2 := (splitQ t1 e2).1
  have t3 := (splitQ t2 e3).1
  exact ⟨nameG t1 e2 c.1, ((Suf.one c.2.2 (by decide) (by decide)).tok t3).1⟩

theorem form_tok {ds : Defs} {nm ts w : W} {k i : Nat} (ht : TokLG ts) (h : form ds nm ts k = some (some (w, i))) : FragG w := by
  unfold form at h
  obtain ⟨⟨u1, e⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨u2, c⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, e3, h⟩ := Option.bind_eq_some_iff.1 h
  have s1 := upto_suf _ _ _ _ _ _ e1
  have s2 := upto_suf _ _ _ _ _ _ e2
  dsimp only at h
  split at h
  · rename_i q
    split at h
    · obtain ⟨⟨w', i'⟩, h, z⟩ := Option.map_eq_some_iff.1 h
      cases z
      split at e3
      · rename_i c8
        obtain ⟨⟨u3, b'⟩, e4, rfl⟩ := Option.map_eq_some_iff.1 e3
        have s3 := s2.trans (Suf.one c8 (by decide) (by decide))
        have s4 := s3.trans (upto_suf _ _ _ _ _ _ e4)
        exact eqn_tok ht s2 s3 s4 (s4.trans (Suf.one q.1 (by decide) (by decide))) h
      · cases e3; simp at q
    · cases h
  · split at h
    · rename_i x b' q
      split at q
      · cases q
      obtain ⟨x1, x2⟩ := scr_tok (s1.tok ht).1 q
      split at h
      · obtain ⟨⟨w', i'⟩, h, z⟩ := Option.map_eq_some_iff.1 h
        cases z; exact mtc_tok ht x1 x2 h
      · cases h
    · cases h

theorem go_tok : ∀ (f : Nat) (ds : Defs) (ts w : W), TokLG ts → go f ds ts = some w → FragG w
  | 0, _, _, _, _, h => by simp [go] at h
  | f + 1, ds, ts, w, ht, h => by
    unfold go at h
    split at h
    · cases h; exact fg_nil
    split at h
    · rename_i h1
      obtain ⟨⟨nm, r⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨u, r'⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨o, e3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨hr, hn⟩ := splitQ ((Suf.one h1 (by decide) (by decide)).tok ht).1 e1
      have hr' := ((upto_suf _ _ _ _ _ _ e2).tok hr).1
      have k1 : FragG ([1] ++ nm) := fg_app (fg_kws _ (by decide)) hn
      split at h
      · obtain ⟨w2, h', rfl⟩ := Option.map_eq_some_iff.1 h
        exact fg_app (fg_app k1 (form_tok hr e3)) (go_tok f _ _ _ hr' h')
      · obtain ⟨w1, e4, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨w2, h', rfl⟩ := Option.map_eq_some_iff.1 h
        exact fg_app (fg_app k1 (body_tok _ _ _ _ _ _ _ _ _ hr e4)) (go_tok f _ _ _ hr' h')
    · obtain ⟨⟨u, r'⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨w1, e4, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨w2, h', rfl⟩ := Option.map_eq_some_iff.1 h
      exact fg_app (body_tok _ _ _ _ _ _ _ _ _ ht e4) (go_tok f _ _ _ ((upto_suf _ _ _ _ _ _ e2).tok ht).1 h')

/-- whole tokens without `::` -/
theorem noCons_tok : ∀ (f : Nat) (ts : W), ts.length < f → TokLG ts → has f ts = false → TokLF ts
  | 0, _, h, _, _ => by omega
  | f + 1, ts, hf, ht, h => by
    have IH : ∀ {a r : W}, splitTok ts = some (a, r) → a ≠ [CONS] ∧ (TokLG r → TokLF r) := by
      intro a r e
      unfold has at h; rw [e] at h
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      have := sp e
      exact ⟨h.1, fun hr => noCons_tok f r (by omega) hr h.2⟩
    cases ht with
    | nil => exact .nil
    | kw t h5 hf' hk h0 => exact .kw t h5 hf' hk ((IH (a := [t]) (by simp [splitTok, h5, hf'])).2 h0)
    | @num r bs h8 hb h0 =>
      have e1 : (bs ++ r).take 8 = bs := List.take_left' h8
      have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
      exact .num bs h8 hb ((IH (a := 5 :: bs) (by
        simp only [List.cons_append, splitTok, ite_true, List.length_append, h8]
        rw [ite_eq_left (by omega)]; simp only [e1, e2])).2 h0)
    | @id r nm hn hb h0 =>
      exact .id nm hn hb ((IH (a := 14 :: (nm.flatMap (fun c => [1, c]) ++ [0])) (by
        simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat, Option.map_some])).2 h0)
    | pp t hk h0 => exact .pp t hk ((IH (a := [t]) (by rcases hk with rfl | rfl <;> simp [splitTok])).2 h0)
    | op t ho => cases ho
    | cm t l u h0 =>
      have n5 : t ≠ 5 := by rintro rfl; exact absurd l (by decide)
      have n14 : t ≠ 14 := by rintro rfl; exact absurd l (by decide)
      exact .cm t l u ((IH (a := [t]) (by simp [splitTok, n5, n14])).2 h0)
    | fn t hb l u h0 =>
      have n5 : t ≠ 5 := by rintro rfl; exact absurd l (by decide)
      have n14 : t ≠ 14 := by rintro rfl; exact absurd l (by decide)
      exact .fn t hb l u ((IH (a := [t]) (by simp [splitTok, n5, n14])).2 h0)
    | cn _ h0 => exact absurd rfl (IH (a := [86]) (r := _) (by simp [splitTok]; rfl)).1

/-- **the list stage gives whole tokens** -/
theorem lst_tokWF {ts o : W} (ht : TokLG ts) (h : lst ts = some o) : TokLG o := by
  unfold lst at h
  split at h
  · cases h; exact ht
  · obtain ⟨w, e, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h; simpa using go_tok _ _ _ _ ht e [] .nil
    · cases h

end LstSpec
