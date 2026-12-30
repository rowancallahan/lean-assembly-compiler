-- SPDX-License-Identifier: GPL-2.0-only
import Reasons
/-! # (2c) Every other entry keeps its bytes, wherever it stops. So all of `Right` is proved. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
section
variable {n : Nat} {D D' : Disk} {V : Vol}
/-! ## Two directories have no cluster in common -/
theorem look_way : ∀ (p : Path) {c}, look D V p c = some .dir → ∃ t, Way D V p c t
  | [], c, _ => ⟨c, rfl⟩
  | a :: p, c, h => by
    rw [look] at h; cases q : Dir.all D V 4096 c with
    | none => rw [q] at h; simp at h
    | some es =>
      rw [q] at h; simp only [Option.map_some] at h
      cases e : those a (es.filter counts) with
      | nil => rw [e] at h; simp at h
      | cons x r => cases r with
        | cons _ _ => rw [e] at h; simp at h
        | nil =>
          rw [e] at h; dsimp only at h; split at h
          · rename_i d; obtain ⟨t, w⟩ := look_way p h; exact ⟨t, es, x, q, e, d, w⟩
          · split at h <;> cases h
/-- the parts of the tree below two entries with different names have nothing in common, nor with the directory itself -/
theorem Kin.under {c k l} (K : Kin D V [c] k l) (s : l.Nodup) {a : Name} {es e} (h : Dir.all D V 4096 c = some es) (t : those a (es.filter counts) = [e]) (d : isDir e) :
    ∃ mine files kE lE, run D V 4096 c = some mine ∧ (es.filter counts).mapM (own D V) = some files ∧ Kin D V [cluster e] kE lE ∧ lE.Nodup ∧ (∀ x ∈ lE, x ∉ mine ++ files.flatten) ∧
      ∀ b e', those b (es.filter counts) = [e'] → isDir e' → b ≠ a → ∃ k' l', Kin D V [cluster e'] k' l' ∧ ∀ x ∈ lE, x ∉ l' := by
  cases K with
  | cons h1 h2 h3 h4 h5 =>
    cases h5; have := h.symm.trans h2; injection this with same; subst same
    have me := (List.mem_filter.1 (show e ∈ those a _ by rw [t]; simp))
    obtain ⟨A, B, ab⟩ := List.append_of_mem me.1
    have hs : subs (es.filter counts) = subs A ++ ([cluster e] ++ subs B) := by
      rw [ab, show A ++ e :: B = A ++ ([e] ++ B) by simp, subs_append, subs_append]; congr 2; simp [subs, d]
    rw [hs] at h4
    obtain ⟨_, lA, _, _, z1, z2, rfl, rfl⟩ := Kin.split _ h4
    obtain ⟨kE, lE, _, lB, u1, u2, rfl, rfl⟩ := Kin.split _ z2
    have cnt := List.nodup_iff_count.1 s; simp only [List.append_nil, List.count_append] at cnt
    refine ⟨_, _, kE, lE, h1, h3, u1, List.nodup_iff_count.2 fun a => by have := cnt a; omega, fun x m q => ?_, fun b e' t' d' ne => ?_⟩
    · have := cnt x; have := List.count_pos_iff.2 m; have := List.count_pos_iff.2 q; simp only [List.count_append] at *; omega
    · have me' := List.mem_filter.1 (show e' ∈ those b _ by rw [t']; simp)
      have nx : e' ≠ e := fun q => by subst q; have a1 := me.2; have a2 := me'.2; simp only [decide_eq_true_eq] at a1 a2; exact ne (a2.symm.trans a1)
      have mx := me'.1; rw [ab] at mx
      have mx : e' ∈ A ∨ e' ∈ B := by simp only [List.mem_append, List.mem_cons, nx, false_or] at mx; exact mx
      rcases mx with mx | mx
      · obtain ⟨k', l', g, g'⟩ := z1.sub (c := cluster e') (List.mem_map.2 ⟨e', List.mem_filter.2 ⟨mx, by simpa using d'⟩, rfl⟩)
        exact ⟨k', l', g, fun x m q => by have := cnt x; have := List.count_pos_iff.2 m; have := List.count_pos_iff.2 (g' q); omega⟩
      · obtain ⟨k', l', g, g'⟩ := u2.sub (c := cluster e') (List.mem_map.2 ⟨e', List.mem_filter.2 ⟨mx, by simpa using d'⟩, rfl⟩)
        exact ⟨k', l', g, fun x m q => by have := cnt x; have := List.count_pos_iff.2 m; have := List.count_pos_iff.2 (g' q); omega⟩
/-- the clusters of the directory `u` are none of those of `t` and of its files -/
theorem ways_apart : ∀ (d p : Path) {c t u k l}, Kin D V [c] k l → l.Nodup → Way D V d c t → Way D V p c u → p ≠ d → ∀ mine files other, run D V 4096 t = some mine → ((ends D V mine).filter counts).mapM (own D V) = some files →
    run D V 4096 u = some other → ∀ x ∈ other, x ∉ mine ++ files.flatten
  | [], [], _, _, _, _, _, _, _, _, _, ne => absurd rfl ne
  | [], b :: p, c, t, u, k, l, K, s, w, ⟨es, e, h1, h2, h3, h4⟩, _ => fun mine files other r f o x m => by
    subst w; obtain ⟨mine', files', kE, lE, a1, a2, a3, a4, a5, _⟩ := K.under s h1 h2 h3
    have := r.symm.trans a1; injection this with this; subst this
    have := h1.symm.trans (all_rows _ _ _ r); injection this with this; subst this
    have := f.symm.trans a2; injection this with this; subst this
    obtain ⟨_, l', g, g'⟩ := h4.mem _ a3
    cases g with
    | cons q1 _ _ _ _ => have := o.symm.trans q1; injection this with this; subst this; exact a5 x (g'.subset (by simp [m]))
  | a :: d, [], c, t, u, k, l, K, s, ⟨es, e, h1, h2, h3, h4⟩, w, _ => fun mine files other r f o x m q => by
    subst w; obtain ⟨mine', files', kE, lE, a1, a2, a3, a4, a5, _⟩ := K.under s h1 h2 h3
    have := o.symm.trans a1; injection this with this; subst this
    obtain ⟨_, l', g, g'⟩ := h4.mem _ a3
    cases g with
    | cons q1 q2 q3 _ _ =>
      have := r.symm.trans q1; injection this with this; subst this
      have := q2.symm.trans (all_rows _ _ _ r); injection this with this; subst this
      have := f.symm.trans q3; injection this with this; subst this
      exact a5 x (g'.subset (List.mem_append_left _ (List.mem_append_left _ q))) (List.mem_append_left _ m)
  | a :: d, b :: p, c, t, u, k, l, K, s, ⟨es, e, h1, h2, h3, h4⟩, ⟨es', e', i1, i2, i3, i4⟩, ne => fun mine files other r f o x m q => by
    have := h1.symm.trans i1; injection this with this; subst this
    obtain ⟨_, _, kE, lE, a1, a2, a3, a4, a5, a6⟩ := K.under s h1 h2 h3
    by_cases ab : b = a
    · subst ab; have := h2.symm.trans i2; injection this with this _; subst this
      exact ways_apart d p a3 a4 h4 i4 (fun g => ne (by rw [g])) mine files other r f o x m q
    · obtain ⟨_, l', K', dis⟩ := a6 b e' i2 i3 ab
      obtain ⟨_, l1, g, g'⟩ := h4.mem _ a3; obtain ⟨_, l2, j, j'⟩ := i4.mem _ K'
      cases g with
      | cons q1 q2 q3 _ _ =>
        have := r.symm.trans q1; injection this with this; subst this
        have := q2.symm.trans (all_rows _ _ _ r); injection this with this; subst this
        have := f.symm.trans q3; injection this with this; subst this
        cases j with
        | cons w1 _ _ _ _ =>
          have := o.symm.trans w1; injection this with this; subst this
          exact dis x (g'.subset (List.mem_append_left _ (List.mem_append_left _ q))) (j'.subset (by simp [m]))
/-! ## The writes, one by one -/
/-- a place in front of the end of the directory -/
def Front (D : Disk) (V : Vol) (mine : List Nat) (q : Nat × Nat) : Prop := ∃ A Z, places V mine = A ++ q :: Z ∧ ∀ x ∈ A ++ [q], live (row D x) = true
/-- a piece of the long name directly in front of the entry `nm` -/
def PieceOf (D : Disk) (V : Vol) (mine : List Nat) (nm : Name) (q : Nat × Nat) : Prop := ∃ A ps y Z, places V mine = A ++ q :: (ps ++ y :: Z) ∧ (∀ x ∈ q :: ps, isPiece nm (row D x)) ∧ isName nm (row D y)
/-- what a write may do: it is in no cluster of a directory (`file`: the clusters of the file with the name `nm`); or it is in the directory in view, and changes only rows that may change -/
def Fair (D : Disk) (V : Vol) (mine l file : List Nat) (nm : Name) (w : Nat × List UInt8) : Prop :=
  (∀ c ∈ l, c ∉ file → ¬(first V c ≤ w.1 ∧ w.1 < first V c + V.per)) ∨
  ((∃ c ∈ mine, first V c ≤ w.1 ∧ w.1 < first V c + V.per) ∧ ∀ i, Front D V mine (w.1, i) → ent w.2 i = row D (w.1, i) ∨ (row D (w.1, i)).getD 0 0 = 0xE5 ∨ isName nm (row D (w.1, i)) ∨ PieceOf D V mine nm (w.1, i))
theorem Idle.fair {D V mine l file nm w} (h : Idle D V l w) : Fair D V mine l file nm w := .inl fun c m _ => h.data c m
/-- writes in the table are in no cluster. `E`: maybe some writes later -/
theorem table_fair (F : Fits n D V) {E : Disk} (h0 : E 0 = D 0) {new : List (Nat × Nat)} (k : ∀ x ∈ new, x.1 < V.top) {mine l file nm} : ∀ w ∈ table E V new, Fair D V mine l file nm w := by
  intro w m; refine .inl fun c _ _ q => ?_
  unfold table at m; dsimp only at m; rw [h0] at m
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, List.any_eq_true, beq_iff_eq] at m
  obtain ⟨i, i1, y, ⟨t, ⟨-, x, x1, x2⟩, rfl⟩, rfl⟩ := m
  have a := k x x1; have b := F.top
  have t2 : (i + 1) * le (D 0) 36 4 ≤ le (D 0) 16 1 * le (D 0) 36 4 := Nat.mul_le_mul_right _ i1
  rw [Nat.add_mul, Nat.one_mul] at t2; have := F.behind c; have := q.1; dsimp only at this; omega
variable {d : Path} {t : Nat} {mine l file : List Nat} {a nm : Name} {X Y : List (Nat × Nat)} {p : Nat × Nat}
theorem Here.places_once (H : Here n D V d t mine l) : (places V mine).Nodup := places_single H.fits mine H.mine_single fun c m => (H.busy c (H.mine_sub m)).1
/-- behind a place that is an end nothing is in front of the end -/
theorem Here.not_front (H : Here n D V d t mine l) (pl : places V mine = X ++ p :: Y) (dead : live (row D p) = false) {q} (m : q ∈ p :: Y) : ¬ Front D V mine q := by
  rintro ⟨A, Z, h, k⟩
  have : p ∈ A ++ [q] := by
    rcases List.mem_cons.1 m with e | m
    · rw [e]; simp
    · have sg := H.places_once; have e := h.symm.trans pl
      rcases List.append_eq_append_iff.1 e with ⟨r, r1, r2⟩ | ⟨r, r1, r2⟩
      · -- A is in front of p: then q is in X or is p
        cases r with
        | nil => simp only [List.nil_append, List.cons.injEq] at r2; rw [r2.1]; simp
        | cons x r => simp only [List.cons_append, List.cons.injEq] at r2; rw [pl, r1, ← r2.1] at sg; rw [List.nodup_append] at sg; exact absurd rfl (sg.2.2 q (by simp) q (by simp [m]))
      · cases r with
        | nil => simp only [List.nil_append, List.cons.injEq] at r2; rw [← r2.1]; simp
        | cons x r => simp only [List.cons_append, List.cons.injEq] at r2; rw [r1, r2.1]; simp
  rw [k p this] at dead; cases dead
/-- one row changes in a sector: it may, or it is an end -/
theorem Here.one_row (H : Here n D V d t mine l) (pm : p ∈ places V mine) {new : List UInt8} (z : new.length ≤ 32) (h : Front D V mine p → (row D p).getD 0 0 = 0xE5 ∨ isName nm (row D p)) : Fair D V mine l file nm (p.1, patch (D p.1) (32 * p.2) new) := by
  obtain ⟨⟨c, c1, c2⟩, i⟩ := places_mem.1 pm
  refine .inr ⟨⟨c, c1, c2⟩, fun j f => ?_⟩; dsimp only
  rw [ent_patch0 (H.full _) i z]; by_cases e : j = p.2
  · subst e; rcases h f with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · rw [if_neg e]; exact .inl rfl
/-- what `pieces` gives are pieces of the name directly in front -/
theorem pieces_run (pl : places V mine = X ++ p :: Y) (nm' : isName a (row D p)) : ∀ s ∈ pieces a (slots D V mine) X.length, PieceOf D V mine a (s.sector, s.at') := by
  intro s m; unfold pieces at m; have m := List.mem_of_mem_take m
  generalize hf : (fun s : Slot => decide (s.e.getD 0 0 ≠ 0xE5 ∧ Dir.piece s.e = true ∧ s.e.getD 13 0 = Dir.sumOf a)) = f at m
  have tk : (slots D V mine).take X.length = X.map fun q => (⟨q.1, q.2, row D q⟩ : Slot) := by rw [slots_places, pl, ← List.map_take, List.take_left' rfl]
  rw [tk] at m
  have all := List.all_eq_true.1 (List.all_takeWhile (l := (X.map fun q => (⟨q.1, q.2, row D q⟩ : Slot)).reverse) (p := f))
  obtain ⟨R, hR⟩ := List.takeWhile_prefix (l := (X.map fun q => (⟨q.1, q.2, row D q⟩ : Slot)).reverse) f
  generalize (X.map fun q => (⟨q.1, q.2, row D q⟩ : Slot)).reverse.takeWhile f = T at *
  obtain ⟨T1, T2, rfl⟩ := List.append_of_mem m
  have e := congrArg List.reverse hR; rw [List.reverse_reverse] at e
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at e
  -- X is R', T2', s, T1'
  obtain ⟨X1, X2, x0, x1, x2⟩ := List.map_eq_append_iff.1 e.symm
  obtain ⟨X3, X4, x3, x4, x5⟩ := List.map_eq_append_iff.1 x2
  obtain ⟨q, X5, x6, x7, x8⟩ := List.map_eq_cons_iff.1 x5
  have sq : (s.sector, s.at') = q := by rw [← x7]
  have pc : ∀ v ∈ T1 ++ s :: T2, isPiece a v.e := fun v m => by have := all v m; rw [← hf] at this; simp only [decide_eq_true_eq] at this; exact this.2
  refine ⟨X1 ++ X3, X5, p, Y, by rw [pl, x0, x3, x6, sq]; simp, fun x mx => ?_, nm'⟩
  rcases List.mem_cons.1 mx with e | mx
  · have := pc s (by simp); rw [← x7] at this; rw [e, sq]; exact this
  · exact pc ⟨x.1, x.2, row D x⟩ (List.mem_append_left _ (List.mem_reverse.1 (by rw [← x8]; exact List.mem_map.2 ⟨x, mx, rfl⟩)))
/-- a sector of the directory without the pieces, and with other bytes for the entry -/
theorem Here.without_fair (H : Here n D V d t mine l) {s : Slot} (pl : places V mine = X ++ (s.sector, s.at') :: Y) (nm' : isName a (row D (s.sector, s.at'))) {new : List UInt8} (z : new.length ≤ 32) :
    ∀ w ∈ (without D s (pieces a (slots D V mine) X.length) new).1 ++ (without D s (pieces a (slots D V mine) X.length) new).2, Fair D V mine l file a w := by
  have run := pieces_run pl nm'
  generalize pieces a (slots D V mine) X.length = ps at *
  have pin : ∀ x ∈ ps, (x.sector, x.at') ∈ places V mine := fun x m => by obtain ⟨_, _, _, _, h, _⟩ := run x m; rw [h]; simp
  have at16 : ∀ x ∈ ps, x.at' < 16 := fun x m => (places_mem.1 (pin x m)).2
  have pm : (s.sector, s.at') ∈ places V mine := by rw [pl]; simp
  have s16 : s.at' < 16 := (places_mem.1 pm).2
  intro w m; rw [without_eq] at m; rcases List.mem_append.1 m with m | m
  · simp only [List.mem_singleton] at m; subst m
    obtain ⟨⟨c, c1, c2⟩, _⟩ := places_mem.1 pm
    refine .inr ⟨⟨c, c1, c2⟩, fun j f => ?_⟩; dsimp only
    have b512 : (patch (D s.sector) (32 * s.at') new).length = 512 := by rw [patch_len (by rw [H.full]; omega)]; exact H.full _
    unfold switched; rcases kills_ent (ps.filter (·.sector = s.sector)) _ b512 (fun x m => at16 x (List.mem_filter.1 m).1) j with k | ⟨⟨x, x1, x2⟩, _⟩
    · rw [k, ent_patch0 (H.full _) s16 z]; by_cases e : j = s.at'
      · subst e; exact .inr (.inr (.inl nm'))
      · rw [if_neg e]; exact .inl rfl
    · have x1 := List.mem_filter.1 x1; have := run x x1.1; rw [x2, show x.sector = s.sector by simpa using x1.2] at this; exact .inr (.inr (.inr this))
  · unfold others at m; simp only [List.mem_map, List.mem_filter, List.mem_eraseDups] at m
    obtain ⟨k, ⟨⟨x, x1, rfl⟩, _⟩, rfl⟩ := m
    obtain ⟨⟨c, c1, c2⟩, _⟩ := places_mem.1 (pin x x1)
    refine .inr ⟨⟨c, c1, c2⟩, fun j f => ?_⟩; dsimp only
    rcases kills_ent (ps.filter (·.sector = x.sector)) _ (H.full x.sector) (fun x m => at16 x (List.mem_filter.1 m).1) j with k | ⟨⟨y, y1, y2⟩, _⟩
    · rw [k]; exact .inl rfl
    · have y1 := List.mem_filter.1 y1; have := run y y1.1; rw [y2, show y.sector = x.sector by simpa using y1.2] at this; exact .inr (.inr (.inr this))
theorem Here.enter_fair (H : Here n D V d t mine l) {e : List UInt8} (el : e.length = 32) {new : List Nat} (fr : ∀ c ∈ new, ok V c ∧ c ∉ l) {data : List UInt8} {gs : List Writes} (h : Files.enter D V mine a e new data = .ok gs) : ∀ g ∈ gs, ∀ w ∈ g, Fair D V mine l file nm w := by
  have F := H.fits; have ok1 := fun c m => (H.busy c m).1
  have prep : ∀ cs : List Nat, (∀ c ∈ cs, ok V c ∧ c ∉ l) → ∀ w ∈ content V cs data ++ table D V (links cs) ++ unknown D V, Fair D V mine l file nm w := fun cs fr w m => (Idle.append (Idle.append (content_idle F ok1 fr data)
    (table_idle F ok1 rfl H.full (fun _ _ => rfl) fun x m => ⟨(fr _ (links_fst _ x m)).1.2, (fr _ (links_fst _ x m)).2⟩)) (unknown_idle F ok1) w m).fair
  have G := enter_good F (fun c m => ok1 c (H.mine_sub m)) el (fun c m => (fr c m).1) h
  unfold Files.enter at h; dsimp only at h; split at h
  · rename_i s q hr
    obtain ⟨X0, Y0, x1, x2, x3, x4⟩ := room_some hr
    obtain ⟨X, Y, p, pl, hX, hY, hp⟩ : ∃ X Y p, places V mine = X ++ p :: Y ∧ X0 = X.map (fun q => ⟨q.1, q.2, row D q⟩) ∧ Y0 = Y.map (fun q => ⟨q.1, q.2, row D q⟩) ∧ s = ⟨p.1, p.2, row D p⟩ := by
      rw [slots_places] at x1; obtain ⟨X, Z, z1, z2, z3⟩ := List.map_eq_append_iff.1 x1; obtain ⟨p, Y, z4, z5, z6⟩ := List.map_eq_cons_iff.1 z3
      exact ⟨X, Y, p, by rw [z1, z4], z2.symm, z6.symm, z5.symm⟩
    subst hp; dsimp only at h x4
    have pm : p ∈ places V mine := by rw [pl]; simp
    have own : Front D V mine p → (row D p).getD 0 0 = 0xE5 ∨ isName nm (row D p) := fun f => by
      rcases x4 with z | z
      · exact absurd f (H.not_front pl (by unfold live; rw [z]; rfl) (by simp))
      · exact .inl z
    have sw : Fair D V mine l file nm (p.1, patch (D p.1) (32 * p.2) e) := H.one_row pm (by omega) own
    have two : ∀ {x y : Writes}, (∀ w ∈ x, Fair D V mine l file nm w) → (∀ w ∈ y, Fair D V mine l file nm w) → ∀ g ∈ [x, y], ∀ w ∈ g, Fair D V mine l file nm w := fun a b g m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl
      · exact a
      · exact b
    have swg : ∀ w ∈ [(p.1, patch (D p.1) (32 * p.2) e)], Fair D V mine l file nm w := fun w m => by rw [List.mem_singleton.1 m]; exact sw
    split at h
    · rename_i z; have dead : live (row D p) = false := by unfold live; rw [z]; rfl
      cases Y with
      | nil => rw [hY] at x3; subst x3; simp only [List.map_nil, List.head?_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact two (prep _ fr) swg
      | cons q Y =>
        rw [hY] at x3; subst x3; simp only [List.map_cons, List.head?_cons] at h
        have qm : q ∈ places V mine := by rw [pl]; simp
        have nq := H.not_front pl dead (q := q) (by simp)
        split at h
        · rename_i e1; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          refine two (prep _ fr) fun w m => ?_
          rw [List.mem_singleton.1 m]
          obtain ⟨⟨c, c1, c2⟩, p16⟩ := places_mem.1 pm
          have bl : (patch (D p.1) (32 * p.2) e).length = 512 := by rw [patch_len (by rw [H.full]; omega)]; exact H.full _
          refine .inr ⟨⟨c, c1, c2⟩, fun j f => ?_⟩; dsimp only
          rw [ent_patch0 bl (places_mem.1 qm).2 (by simp), if_neg (fun g => nq (by rw [g, ← e1] at f; exact f)), ent_patch0 (H.full _) p16 (by omega), if_neg (fun g => H.not_front pl dead (q := p) (by simp) (by rw [g] at f; exact f))]
          exact .inl rfl
        · rename_i e1; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          refine two (fun w m => ?_) swg
          rcases List.mem_append.1 m with m | m
          · exact prep _ fr w m
          · split at m
            · simp at m
            · rw [List.mem_singleton.1 m]
              rcases next_place F H.mine_single (fun c m => ok1 c (H.mine_sub m)) pl with ⟨g, _⟩ | ⟨_, g, _⟩
              · exact absurd g e1
              · have := H.one_row (file := file) (nm := nm) qm (new := [0]) (by simp) fun f => absurd f nq
                rw [g] at this; exact this
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact two (prep _ fr) swg
  · split at h
    · cases h
    · split at h
      · rename_i g cs last hl; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        have fc := fun c m => fr c (List.mem_cons_of_mem g m); have og := fr g (by simp)
        have lk : ∀ x ∈ links [g] ++ links cs, x.1 < V.top ∧ x.1 ∉ l := fun x m => by
          rcases List.mem_append.1 m with m | m
          · have := links_fst _ x m; exact ⟨(fr _ (List.mem_singleton.1 this ▸ by simp)).1.2, (fr _ (List.mem_singleton.1 this ▸ by simp)).2⟩
          · exact ⟨(fc _ (links_fst _ x m)).1.2, (fc _ (links_fst _ x m)).2⟩
        intro x m w mw; simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl
        · simp only [List.mem_append] at mw; rcases mw with ((mw | mw) | mw) | mw
          · obtain ⟨i, i1, rfl⟩ := List.mem_map.1 mw; simp only [List.mem_range'_1] at i1
            exact .inl fun c m _ q => og.2 (F.apart (ok1 c m) og.1 q.1 q.2 i1.1 i1.2 ▸ m)
          · exact (content_idle F ok1 fc data w mw).fair
          · exact table_fair F rfl (fun x m => (lk x (by simpa using m)).1) w mw
          · exact (unknown_idle F ok1 w mw).fair
        · exact table_fair F (carry_zero (G _ List.mem_cons_self)) (by simpa using (ok1 last (H.mine_sub (List.mem_of_getLast? hl))).2) w mw
      · cases h
theorem Here.make_fair (H : Here n D V d t mine l) (al : a.length = 11) {mark : UInt8} {size k : Nat} {data : Nat → List UInt8} {gs : List Writes} (h : Files.make D V mine a mark size k data = .ok gs) : ∀ g ∈ gs, ∀ w ∈ g, Fair D V mine l file nm w := by
  have fr : ∀ j, ∀ c ∈ spare D V j, ok V c ∧ c ∉ l := fun j c m => ⟨spare_ok m, fun q => (H.busy c q).2 (spare_free m)⟩
  unfold Files.make at h; dsimp only at h; generalize (room a (slots D V mine)).isNone = m at h
  cases m <;> simp only [if_true, if_false, Bool.false_eq_true] at h <;> split at h
  · cases h
  · exact H.enter_fair (fresh_len al _ _ _) (fr _) h
  · cases h
  · exact H.enter_fair (fresh_len al _ _ _) (fr _) h
theorem Here.swap_fair (H : Here n D V d t mine l) {s : Slot} (pm : (s.sector, s.at') ∈ places V mine) (sl : s.e.length = 32) (nm' : isName a (row D (s.sector, s.at'))) {old : List Nat} (ho : ∀ c ∈ old, ok V c) {data : List UInt8} {gs : List Writes} (h : Files.swap D V s old data = .ok gs) :
    ∀ g ∈ gs, ∀ w ∈ g, Fair D V mine l file a w := by
  have F := H.fits; have ok1 := fun c m => (H.busy c m).1
  have fr : ∀ j, ∀ c ∈ spare D V j, ok V c ∧ c ∉ l := fun j c m => ⟨spare_ok m, fun q => (H.busy c q).2 (spare_free m)⟩
  unfold Files.swap at h; dsimp only at h; split at h
  · cases h
  simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  have fr := fr (clusters V data.length)
  generalize spare D V (clusters V data.length) = new at *
  have lk := fun x m => (fr _ (links_fst new x m)).1.2
  have G := ((content_good F (fun c m => (fr c m).1) data).append (table_good F H.full rfl lk)).append (unknown_good F)
  intro g m w mw; simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl
  · simp only [List.mem_append] at mw; rcases mw with (mw | mw) | mw
    · exact (content_idle F ok1 fr data w mw).fair
    · exact table_fair F rfl lk w mw
    · exact (unknown_idle F ok1 w mw).fair
  · rw [List.mem_singleton.1 mw]; exact H.one_row pm (by rw [points_len sl]; omega) fun _ => .inr nm'
  · exact table_fair F (carry_zero G) (fun x m => by obtain ⟨c, c1, rfl⟩ := List.mem_map.1 m; exact (ho c c1).2) w mw
theorem Here.longer_fair (H : Here n D V d t mine l) {s : Slot} (pm : (s.sector, s.at') ∈ places V mine) (sl : s.e.length = 32) (nm' : isName a (row D (s.sector, s.at'))) (nd : ¬ isDir s.e) {old : List Nat} (ho : own D V s.e = some old) {more : List UInt8} {gs : List Writes} (h : Files.longer D V s old more = .ok gs) :
    ∀ g ∈ gs, ∀ w ∈ g, Fair D V mine l old a w := by
  have F := H.fits; have ok1 := own_ok ho; have so := own_full F ho
  have sz : le s.e 28 4 ≤ old.length * V.per * 512 := by
    unfold own at ho; rw [if_neg nd] at ho; split at ho
    · omega
    · rw [chain_len _ _ _ ho]; exact clusters_enough F.per _
  unfold Files.longer at h; dsimp only at h; split at h
  · cases h
  split at h
  · exact H.swap_fair pm sl nm' ok1 h
  rename_i ce; have ce := Decidable.not_not.1 ce
  have enough := clusters_enough F.per ((old.flatMap (Fat.bytes D V)).take (le s.e 28 4) ++ more).length; rw [ce] at enough
  cases h; intro g m w mw; simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl
  · split at mw
    · simp at mw
    · rename_i mn; have pos : 0 < more.length := List.length_pos_iff.2 mn
      have ne : old ≠ [] := by rintro rfl; rw [List.length_nil, Nat.zero_mul, Nat.zero_mul, List.length_append] at enough; omega
      have dl : le s.e 28 4 ≤ ((old.flatMap (Fat.bytes D V)).take (le s.e 28 4) ++ more).length := by
        rw [List.length_append, List.length_take, bytes_flat, flat_len H.full, flat_range]; omega
      obtain ⟨A, C, S, _⟩ := cut_last (V := V) ne (k := le s.e 28 4 / 512) (m := (((old.flatMap (Fat.bytes D V)).take (le s.e 28 4) ++ more).length + 511) / 512 - le s.e 28 4 / 512) so (by omega)
      have m := (List.of_mem_zip mw).1
      have : w.1 ∈ old.flatMap fun c => List.range' (first V c) V.per := by rw [S]; simp only [List.mem_append]; exact .inl (.inr m)
      simp only [List.mem_flatMap, List.mem_range'_1] at this; obtain ⟨e, e1, e2⟩ := this
      exact .inl fun c mc nc q => nc (F.apart (H.busy c mc).1 (ok1 e e1) q.1 q.2 e2.1 e2.2 ▸ e1)
  · rw [List.mem_singleton.1 mw]; exact H.one_row pm (by rw [points_len sl]; omega) fun _ => .inr nm'
/-- **Every write of every operation is fair** -/
theorem writes_fair (full : Full D) (hV : vol (D 0) = some V) (ht : V.top ≤ 65536) (hs : sound n D V = true) {op : Op} {w : Spot} (hw : seek D V op.path = .ok w) {gs : List Writes} (h : writes D V op w = .ok gs) (H : Here n D V d w.up w.dir l) :
    ∃ file, (file = [] ∨ ∃ e ∈ (ends D V w.dir).filter counts, own D V e = some file) ∧ ∀ g ∈ gs, ∀ x ∈ g, Fair D V w.dir l file w.a x := by
  obtain ⟨pe, fp, _, fd⟩ := seek_here full hV ht hs hw
  have fa : fineB w.a = true := fp _ (by rw [pe]; simp)
  have da := fine_dots fa; have F := H.fits; have ok1 := fun c m => (H.busy c m).1
  rcases fd with ⟨fn, em⟩ | ⟨s, i, fs, em⟩
  · unfold writes at h; rw [fn] at h
    cases op with
    | read p => cases h
    | write p data => exact ⟨[], .inl rfl, H.make_fair (fine_len fa) h⟩
    | mkdir p => exact ⟨[], .inl rfl, H.make_fair (fine_len fa) h⟩
    | append p m =>
      cases m with
      | nil => dsimp only at h; rw [if_pos rfl] at h; exact ⟨[], .inl rfl, H.make_fair (fine_len fa) h⟩
      | cons => cases h
    | delete p => cases h
    | rename p q => cases h
    | rmdir p => cases h
  · obtain ⟨X, Y, W, Xi, se⟩ := named_found (show (s, i) ∈ named D V w.dir w.a by rw [em]; simp)
    have U := named_alone (D := D) (V := V) da em
    have me := (List.mem_filter.1 (show s.e ∈ those w.a _ by rw [U]; simp)).1
    have nm' : isName w.a (row D (s.sector, s.at')) := ⟨W.listed, W.name⟩
    have sl : s.e.length = 32 := by rw [se]; exact H.row_len W.at_p
    have rm : ∀ old : List Nat, (∀ c ∈ old, ok V c) → ∀ g ∈ remove D V s (pieces w.a (slots D V w.dir) i) old, ∀ x ∈ g, Fair D V w.dir l [] w.a x := fun old ho g m x mx => by
      have wf := H.without_fair (file := []) W.places nm' (new := [0xE5]) (by simp); rw [Xi] at wf
      unfold remove at m; dsimp only at m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl
      · exact (unknown_idle F ok1 x mx).fair
      · exact wf x (List.mem_append_left _ mx)
      · rcases List.mem_append.1 mx with mx | mx
        · exact table_fair F rfl (fun y my => by obtain ⟨c, c1, rfl⟩ := List.mem_map.1 my; exact (ho c c1).2) x mx
        · exact wf x (List.mem_append_right _ mx)
    unfold writes at h; rw [fs] at h
    cases op with
    | read p => cases h
    | write p data =>
      dsimp only at h; split at h
      · cases h
      · split at h
        · cases h
        · rename_i old ho; exact ⟨[], .inl rfl, H.swap_fair W.at_p sl nm' (own_ok ho) h⟩
    | append p m =>
      dsimp only at h; split at h
      · cases h
      · rename_i nd; split at h
        · cases h
        · rename_i old ho; exact ⟨old, .inr ⟨s.e, me, ho⟩, H.longer_fair W.at_p sl nm' nd ho h⟩
    | delete p =>
      dsimp only at h; split at h
      · cases h
      · split at h
        · cases h
        · rename_i old ho; injection h with h; subst h; exact ⟨[], .inl rfl, rm old (own_ok ho)⟩
    | mkdir p => cases h
    | rename p q =>
      dsimp only at h; unfold renamed at h; split at h
      · cases h
      · rename_i fb; have fb : fineB (q.getLastD []) = true := by simpa using fb
        split at h
        · cases h
        · split at h
          · cases h
          · injection h with h; subst h; refine ⟨[], .inl rfl, fun g m x mx => ?_⟩
            have wf := H.without_fair (file := []) W.places nm' (new := q.getLastD []) (by rw [fine_len fb]; omega); rw [Xi] at wf
            simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl
            · exact wf x (List.mem_append_left _ mx)
            · exact wf x (List.mem_append_right _ mx)
    | rmdir p =>
      dsimp only at h; split at h
      · unfold emptied at h; split at h
        · rename_i es old h1 h2; split at h
          · cases h
          · injection h with h; subst h; exact ⟨[], .inl rfl, rm old (run_ok _ _ _ h2)⟩
        · cases h
      · cases h
/-! ## On the disk -/
/-- wherever it stops, a sector holds what it held, or one of the blocks that were written there -/
theorem halts_sector {D' : Disk} : ∀ {gs : List Writes} {D : Disk}, Halts D gs D' → ∀ s, D' s = D s ∨ ∃ g ∈ gs, (s, D' s) ∈ g
  | [], _, h, s => .inl (by rw [show D' = _ from h])
  | g :: gs, D, h, s => by
    rcases h with h | h
    · exact (h s).imp_right fun m => ⟨g, by simp, m⟩
    · rcases halts_sector h s with e | ⟨g', m, k⟩
      · rcases carry_part D g s with q | q
        · exact .inl (e.trans q)
        · exact .inr ⟨g, by simp, by rw [e]; exact q⟩
      · exact .inr ⟨g', by simp [m], k⟩
theorem rows_places (D : Disk) (V : Vol) (cs) : rows D V cs = (places V cs).map fun q => (q.1, q.2, row D q) := by
  unfold rows places; rw [List.map_flatMap]; congr 1; funext c; rw [List.map_flatMap]; congr 1
theorem split_once {A : Type} {q : A} : ∀ {a a' z z' : List A}, (a ++ q :: z).Nodup → a ++ q :: z = a' ++ q :: z' → z = z'
  | [], [], _, _, _, h => by simpa using h
  | [], x :: a', z, z', s, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; rw [List.nil_append, List.nodup_cons] at s; exact absurd (h.2 ▸ by simp) s.1
  | x :: a, [], z, z', s, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; rw [List.cons_append, List.nodup_cons] at s; exact absurd (h.1 ▸ by simp) s.1
  | x :: a, y :: a', z, z', s, h => by
    simp only [List.cons_append, List.cons.injEq] at h; rw [List.cons_append, List.nodup_cons] at s; exact split_once s.2 h.2
end
/-- **(2c) Every other entry of every directory keeps its 32 bytes at its place**, wherever it stops -/
theorem kept (n : Nat) (D : Disk) (op : Op) (os : List Order) (D' : Disk) (V : Vol) (d : Path) (c : Nat) (cs : List Nat) (hD : ∀ i, (D i).length = 512) (h : change n D op = .ok os) (st : Stop D os D') (hV : vol (D 0) = some V) (td : tree D d = some .dir)
    (hc : Dir.into D V d V.root = some c) (hr : run D V 4096 c = some cs) (a : List (Nat × Nat × List UInt8)) (s i : Nat) (e : List UInt8) (z : List (Nat × Nat × List UInt8)) (hz : rows D V cs = a ++ (s, i, e) :: z) (hl : ∀ y ∈ a ++ [(s, i, e)], y.2.2.getD 0 0 ≠ 0) :
    (entries (D' s))[i]? = some e ∨ e.getD 0 0 = 0xE5 ∨
      (d = op.path.dropLast ∧ (isName (op.path.getLastD []) e ∨ (isPiece (op.path.getLastD []) e ∧ ∃ ps y z', z = ps ++ y :: z' ∧ (∀ x ∈ ps, isPiece (op.path.getLastD []) x.2.2) ∧ isName (op.path.getLastD []) y.2.2))) := by
  obtain ⟨V', w, gs, ea, hV', ht, hs, ty, hw, hg, rfl⟩ := change_ok h
  have := hV.symm.trans hV'; injection this with this; subst this
  obtain ⟨pe, fp, ⟨l, H⟩, _⟩ := seek_here hD hV ht hs hw
  have la : op.path.getLastD [] = w.a := by rw [pe]; simp
  rw [la]
  obtain ⟨file, hf, fair⟩ := writes_fair hD hV ht hs hw hg H
  obtain ⟨k, K⟩ := H.kin
  -- the way to `d`
  rw [H.tree] at td; split at td
  · cases td
  rename_i nd; have nd : ∀ a ∈ d, a ∉ dots := fun a m q => nd ⟨a, m, q⟩
  obtain ⟨u, U⟩ := look_way d td
  have := hc.symm.trans (U.into ht d nd); injection this with this; subst this
  have Hd : Here n D V d c cs l := ⟨hD, hV, hs, ht, ⟨k, K⟩, H.single, U, hr, nd⟩
  -- the row by its place
  rw [rows_places] at hz
  obtain ⟨A, Z0, z1, z2, z3⟩ := List.map_eq_append_iff.1 hz; obtain ⟨q, Z, z4, z5, z6⟩ := List.map_eq_cons_iff.1 z3
  subst z4; simp only [Prod.mk.injEq] at z5; obtain ⟨rfl, rfl, rfl⟩ := z5
  have qm : q ∈ places V cs := by rw [z1]; simp
  obtain ⟨⟨cq, q1, q2⟩, q16⟩ := places_mem.1 qm
  have en : ∀ b : List UInt8, (entries b)[q.2]? = some (ent b q.2) := fun b => by unfold entries ent; simp [q16]
  have fq : Front D V cs q := ⟨A, Z, z1, fun x m => by
    have : (x.1, x.2, row D x) ∈ a ++ [(q.1, q.2, row D q)] := by
      rcases List.mem_append.1 m with m | m
      · exact List.mem_append_left _ (z2 ▸ List.mem_map.2 ⟨x, m, rfl⟩)
      · rw [List.mem_singleton.1 m]; simp
    unfold live; simpa using hl _ this⟩
  rw [en]
  rcases halts_sector (stop_orders _ _ _ st) q.1 with b | ⟨g, g1, g2⟩
  · exact .inl (by rw [b]; rfl)
  obtain ⟨_, _, files, _, _, _, _, m1, _, _⟩ := H.at
  have fin : file ⊆ files.flatten := by
    rcases hf with rfl | ⟨x, x1, x2⟩
    · simp
    · obtain ⟨r, r1, r2⟩ := mapM_mem _ _ _ m1 x x1; have := x2.symm.trans r2; injection this with this; subst this
      exact fun c m => List.mem_flatten.2 ⟨_, r1, m⟩
  have cl := Hd.mine_sub q1
  by_cases same : d = op.path.dropLast
  · subst same
    have ct : c = w.up := by have := U.into ht _ nd; have h2 := H.way.into ht _ nd; rw [this] at h2; injection h2
    subst ct; have := hr.symm.trans H.run; injection this with this; subst this
    rcases fair g g1 _ g2 with f | ⟨_, f⟩
    · refine absurd q2 (f cq cl fun mf => ?_)
      rcases hf with rfl | ⟨x, x1, x2⟩
      · simp at mf
      · obtain ⟨_, _, _, _, _, _, sb, m2, _, rfl⟩ := H.at
        obtain ⟨r, r1, r2⟩ := mapM_mem _ _ _ m2 x x1; have := x2.symm.trans r2; injection this with this; subst this
        have := List.nodup_iff_count.1 (H.single.sublist sb) cq; simp only [List.count_append] at this
        have a1 := List.count_pos_iff.2 q1; have a2 := List.count_pos_iff.2 (List.mem_flatten.2 ⟨_, r1, mf⟩); omega
    · rcases f q.2 fq with r | r | r | ⟨A', ps, y, Z', p1, p2, p3⟩
      · exact .inl (by rw [r])
      · exact .inr (.inl r)
      · exact .inr (.inr ⟨rfl, .inl r⟩)
      · have e := split_once (by rw [← z1]; exact Hd.places_once) (z1.symm.trans p1)
        refine .inr (.inr ⟨rfl, .inr ⟨p2 q (by simp), ps.map (fun q => (q.1, q.2, row D q)), (y.1, y.2, row D y), Z'.map (fun q => (q.1, q.2, row D q)), ?_, fun x m => ?_, p3⟩⟩)
        · rw [← z6, e]; simp
        · obtain ⟨v, v1, rfl⟩ := List.mem_map.1 m; exact p2 v (by simp [v1])
  · have ap := ways_apart _ _ K H.single H.way U same _ _ _ H.run m1 hr cq q1
    simp only [List.mem_append, not_or] at ap
    rcases fair g g1 _ g2 with f | ⟨⟨c', c1, c2⟩, _⟩
    · exact absurd q2 (f cq cl fun mf => ap.2 (fin mf))
    · exact absurd (H.fits.apart (H.busy cq cl).1 (H.busy c' (H.mine_sub c1)).1 q2.1 q2.2 c2.1 c2.2 ▸ c1) ap.1
/-- **The whole promise of spec/Files.lean**, for files at most `most` = 900000 bytes long and disks with cluster numbers below `wide` = 65536 -/
theorem right : Right most wide change := ⟨does, safe, goes_on, kept, settled, inside, reasons⟩
end Files
