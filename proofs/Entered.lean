-- SPDX-License-Identifier: GPL-2.0-only
import Grown
/-! # A new entry in a directory: where there is room for it, and the switch. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
/-! ## Places in their order -/
theorem blocks_get : ∀ (S : List Nat) (i : Nat), (S.flatMap fun s => (List.range 16).map fun i => (s, i))[i]? = (S[i / 16]?).map (·, i % 16)
  | [], i => by simp
  | s :: S, i => by
    rw [List.flatMap_cons]; by_cases h : i < 16
    · rw [List.getElem?_append_left (by simpa using h), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; simp [h]
    · rw [List.getElem?_append_right (by simp; omega)]; simp only [List.length_map, List.length_range]; rw [blocks_get S (i - 16)]
      have a : i / 16 = (i - 16) / 16 + 1 := by omega
      have b : i % 16 = (i - 16) % 16 := by omega
      rw [a, b, List.getElem?_cons_succ]
theorem places_get (V : Vol) (cs : List Nat) (i : Nat) : (places V cs)[i]? = ((cs.flatMap fun c => List.range' (first V c) V.per)[i / 16]?).map (·, i % 16) := by
  rw [← blocks_get]; unfold places; rw [List.flatMap_assoc]
/-- the place behind `p`: in the same sector, or the first one of a sector that begins there -/
theorem next_place {n D V} (F : Fits n D V) {cs : List Nat} (s : cs.Nodup) (k : ∀ c ∈ cs, ok V c) {X Y : List (Nat × Nat)} {p q : Nat × Nat} (h : places V cs = X ++ p :: q :: Y) :
    (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 ≠ p.1 ∧ q.2 = 0 ∧ ∀ x ∈ X ++ [p], x.1 ≠ q.1) := by
  have sg := sectors_single F cs s k
  have g := places_get V cs; rw [h] at g; generalize (cs.flatMap fun c => List.range' (first V c) V.per) = S at *
  have g1 : some p = (S[X.length / 16]?).map (·, X.length % 16) := by rw [← g]; simp
  have g2 : some q = (S[(X.length + 1) / 16]?).map (·, (X.length + 1) % 16) := by rw [← g]; simp
  obtain ⟨a, a1, a2⟩ := Option.map_eq_some_iff.1 g1.symm; obtain ⟨b, b1, b2⟩ := Option.map_eq_some_iff.1 g2.symm
  subst a2; subst b2; dsimp only
  have inj : ∀ i j x, S[i]? = some x → S[j]? = some x → i = j := fun i j x h1 h2 => by
    obtain ⟨i1, h1⟩ := List.getElem?_eq_some_iff.1 h1; obtain ⟨j1, h2⟩ := List.getElem?_eq_some_iff.1 h2
    exact (List.getElem_inj sg).1 (h1.trans h2.symm)
  by_cases z : (X.length + 1) % 16 = 0
  · refine .inr ⟨fun e => ?_, z, fun x m e => ?_⟩
    · subst e; have := inj _ _ _ a1 b1; omega
    · obtain ⟨i, i1, i2⟩ := List.mem_iff_getElem.1 m
      have gi := g i; rw [show X ++ (a, X.length % 16) :: (b, (X.length + 1) % 16) :: Y = (X ++ [(a, X.length % 16)]) ++ (b, (X.length + 1) % 16) :: Y by simp, List.getElem?_append_left i1, List.getElem?_eq_getElem i1, i2] at gi
      obtain ⟨c, c1, c2⟩ := Option.map_eq_some_iff.1 gi.symm; rw [← c2] at e; dsimp only at e; subst e
      have := inj _ _ _ c1 b1; simp at i1; omega
  · have : (X.length + 1) / 16 = X.length / 16 := by omega
    rw [this, a1] at b1; injection b1 with e; exact .inl ⟨e.symm, by omega⟩
/-! ## `room` -/
theorem room_some {a : Name} {l : List Slot} {s q} (h : room a l = some (s, q)) : ∃ X Y, l = X ++ s :: Y ∧ (∀ x ∈ X, live x.e = true) ∧ q = Y.head? ∧ (s.e.getD 0 0 = 0 ∨ s.e.getD 0 0 = 0xE5) := by
  unfold room at h; dsimp only at h
  simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨s', q', r⟩, h1, h2⟩ := h
  simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
  have m := List.mem_of_mem_head? h1
  have m : (s', q', r) ∈ ((l.take ((l.takeWhile (·.e.getD 0 0 != 0)).length + 1)).zip (((l.drop 1 |>.map some).append [none]).zip (none :: l.map some))).filter fun (s, _, _) => s.e.getD 0 0 = 0 ∨ s.e.getD 0 0 = 0xE5 := by
    rcases List.mem_append.1 m with m | m
    · exact (List.mem_filter.1 m).1
    · exact m
  obtain ⟨m, k⟩ := List.mem_filter.1 m; simp only [decide_eq_true_eq] at k
  obtain ⟨i, i1, i2⟩ := List.mem_iff_getElem.1 m
  rw [List.getElem_zip, List.getElem_zip] at i2; simp only [Prod.mk.injEq] at i2; obtain ⟨j1, j2, -⟩ := i2
  simp only [List.length_zip, List.length_take] at i1
  rw [List.getElem_take] at j1
  have il : i < l.length := by omega
  refine ⟨l.take i, l.drop (i + 1), ?_, fun x m => ?_, ?_, k⟩
  · rw [← j1, List.getElem_cons_drop]; simp
  · have pre : l.take i <+: l.takeWhile (·.e.getD 0 0 != 0) := by
      rw [List.prefix_iff_eq_take.1 (List.takeWhile_prefix (l := l) (·.e.getD 0 0 != 0))]; exact List.take_prefix_take_left (by omega)
    exact List.all_eq_true.1 List.all_takeWhile x (pre.subset m)
  · rw [← j2]; simp only [List.append_eq, List.head?_drop]
    by_cases e : i + 1 < l.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem?_eq_getElem e]; simp [Nat.add_comm]
    · rw [List.getElem_append_right (by simp; omega), List.getElem?_eq_none (by omega)]; simp
theorem while_cut {A : Type} (f : A → Bool) : ∀ l : List A, (∀ x ∈ l, f x = true) ∨ ∃ X x Y, l = X ++ x :: Y ∧ l.takeWhile f = X ∧ f x = false
  | [] => .inl (by simp)
  | x :: l => by
    cases h : f x with
    | false => exact .inr ⟨[], x, l, rfl, by rw [List.takeWhile_cons, h]; rfl, h⟩
    | true =>
      rcases while_cut f l with g | ⟨X, y, Y, g1, g2, g3⟩
      · exact .inl (by simpa [h] using g)
      · exact .inr ⟨x :: X, y, Y, by rw [g1]; rfl, by rw [List.takeWhile_cons, if_pos h, g2], g3⟩
theorem room_none {a : Name} {l : List Slot} (h : room a l = none) : ∀ x ∈ l, live x.e = true := by
  unfold room at h; dsimp only at h
  simp only [Option.map_eq_none_iff, List.head?_eq_none_iff, List.append_eq_nil_iff] at h; obtain ⟨_, h⟩ := h
  rcases while_cut (fun s : Slot => s.e.getD 0 0 != 0) l with g | ⟨X, x, Y, g1, g2, g3⟩
  · exact g
  · exfalso
    rw [g2] at h; have dead : x.e.getD 0 0 = 0 := by simpa using g3
    have h := List.filter_eq_nil_iff.1 h
    have len : X.length < ((l.take (X.length + 1)).zip (((l.drop 1 |>.map some).append [none]).zip (none :: l.map some))).length := by
      rw [g1]; simp
    have m := h _ (List.getElem_mem len)
    rw [List.getElem_zip] at m; simp only [List.getElem_take] at m
    have e : l[X.length]'(by rw [g1]; simp) = x := by simp only [g1]; simp
    rw [e, dead] at m; simp at m
/-! ## The switch -/
section
variable {n : Nat} {D D' : Disk} {V : Vol} {d : Path} {t : Nat} {mine l : List Nat} {a : Name} {X Y : List (Nat × Nat)} {p : Nat × Nat}
/-- what an entry stands for: a directory, a file, and what is below -/
def what (D : Disk) (V : Vol) (e : List UInt8) (r : Path) : Option Node := if isDir e then look D V r (cluster e) else if r = [] then some (.file (body D V e)) else none
/-- the entry `e` and its clusters `cs` are complete on the disk `D`, and stand for `X`, with nothing below -/
structure Holds (D : Disk) (V : Vol) (a : Name) (e : List UInt8) (cs : List Nat) (X : Option Node) : Prop where
  len : e.length = 32
  name : e.take 11 = a
  live : live e = true
  counts : counts e = true
  owns : ∃ fN kN lN, [e].mapM (own D V) = some fN ∧ Kin D V (subs [e]) kN lN ∧ fN.flatten ++ lN = cs
  what : ∀ D', (∀ c ∈ cs, Keep D D' V c) → what D' V e [] = X ∧ ∀ b r, Files.what D' V e (b :: r) = none
/-- **The new entry is in its place**: `X` in front of it stays, and it stands at a deleted one, or at the end and behind it is the new end -/
theorem Here.put_in (H : Here n D V d t mine l) (ha : a ∉ dots) (free : those a ((ends D V mine).filter counts) = []) (pl : places V mine = X ++ p :: Y) (bf : (X.map (row D)).all live = true) {b e : List UInt8} (hb : b.length = 512)
    {cs : List Nat} {N : Option Node} (h : Holds D V a e cs N) (sg : cs.Nodup) (fr : ∀ c ∈ cs, ok V c ∧ c ∉ l) (r1 : row (set D p.1 b) p = e) (r2 : ∀ q ∈ X, row (set D p.1 b) q = row D q)
    (r3 : (live (row D p) = true ∧ counts (row D p) = false ∧ ∀ q ∈ Y, row (set D p.1 b) q = row D q) ∨ (live (row D p) = false ∧ ∀ q, Y.head? = some q → live (row (set D p.1 b) q) = false)) :
    Files.tree (set D p.1 b) = put (Files.tree D) (d ++ [a]) N ∧ Files.sound n (set D p.1 b) V = true := by
  have ce : [e].filter counts = [e] := by rw [List.filter_cons_of_pos h.counts]; rfl
  have m : p ∈ places V mine := by rw [pl]; simp
  obtain ⟨P, Q, e1, e2⟩ : ∃ P Q, (ends D V mine).filter counts = P ++ [] ++ Q ∧ (ends (set D p.1 b) V mine).filter counts = P ++ [e] ++ Q := by
    unfold ends; rw [pl]; rcases r3 with ⟨l1, l2, l3⟩ | ⟨l1, l2⟩
    · obtain ⟨P, Q, q1, q2⟩ := rows_change (row D) (row (set D p.1 b)) (X := X) (Y := Y) (p := p) bf (fun q m => (List.mem_append.1 m).elim (fun m => .inl (r2 q m)) fun m => .inl (l3 q m)) l1 (by rw [r1]; exact h.live)
      rw [r1, ce] at q2; rw [List.filter_cons_of_neg (by simp [l2])] at q1; exact ⟨P, Q, q1, q2⟩
    · obtain ⟨P, q1, q2⟩ := rows_end (row D) (row (set D p.1 b)) (X := X) (Y := Y) (p := p) bf (fun q m => .inl (r2 q m)) l1 (by rw [r1]; exact h.live) l2
      rw [r1, ce] at q2; exact ⟨P, [], by simpa using q1, by simpa using q2⟩
  obtain ⟨fN, kN, lN, o1, o2, o3⟩ := h.owns
  obtain ⟨l2, H2, m2, L⟩ := H.switch m hb e1 e2 (fO := []) (kO := []) (lO := []) rfl .nil o1 o2 (by rw [o3]; exact sg) (fun c m => .inr (fr c (o3 ▸ m)).2) (ns := [a]) (by simp) (by simp [h.name])
  obtain ⟨_, _, _, S4⟩ := H.sector m hb
  have W := h.what (set D p.1 b) fun c m => S4 c (fr c m).1 fun q => (fr c m).2 (H.mine_sub q)
  rw [e1, List.append_nil, those_append] at free
  have fr2 := List.append_eq_nil_iff.1 free
  have T2 := fun r => H2.tree_name ha (es := [e]) (by rw [e2, those_mid fr2.1 fr2.2, those_one h.name]) r
  refine ⟨put_tree L (by rw [H.tree_dir, H2.tree_dir]) ?_ fun b r => ?_, H2.sound⟩
  · rw [T2]; simpa [Files.what] using W.1
  · rw [T2, H.tree_name ha (es := []) (by rw [e1, List.append_nil, those_append, free])]
    have := W.2 b r; unfold Files.what at this; dsimp only; rw [this]
/-- the rows behind the end do not matter -/
theorem ends_dead (pl : places V mine = X ++ p :: Y) (dead : live (row D p) = false) (h : ∀ q ∈ X ++ [p], row D' q = row D q) : ends D' V mine = ends D V mine := by
  have e : ∀ E : Disk, live (row E p) = false → ends E V mine = (X.map (row E)).takeWhile live := fun E k => by
    unfold ends; rw [pl, List.map_append, List.map_cons, List.takeWhile_append]; split
    · rename_i q; rw [List.takeWhile_cons, if_neg (by simp [k]), List.append_nil]; exact (List.takeWhile_prefix _ |>.eq_of_length q).symm
    · rfl
  rw [e D dead, e D' (by rw [h p (by simp)]; exact dead)]; congr 1; exact List.map_congr_left fun q m => h q (by simp [m])
/-- what the preparation of `cs` gives, whatever else is written elsewhere -/
def Prepared (D : Disk) (V : Vol) (a : Name) (e : List UInt8) (cs : List Nat) (data : List UInt8) (N : Option Node) : Prop := ∀ (g : Writes) (new : List (Nat × Nat)), (∀ x ∈ new, x.1 < V.top) → (new.map (·.1)).Nodup → links cs ⊆ new →
  content V cs data ⊆ g → table D V new ⊆ g → (∀ w ∈ g, w ∈ content V cs data ∨ w ∈ table D V new ∨ w ∈ unknown D V ∨ ∃ c, ok V c ∧ c ∉ cs ∧ first V c ≤ w.1 ∧ w.1 < first V c + V.per) → Holds (carry D g) V a e cs N
/-- **A new entry, where the directory has room** -/
theorem Here.enter (H : Here n D V d t mine l) (ha : a ∉ dots) (free : those a ((ends D V mine).filter counts) = []) {e : List UInt8} {cs : List Nat} {data : List UInt8} {N : Option Node} (P : Prepared D V a e cs data N) (el : e.length = 32) (lv : live e = true)
    (sg : cs.Nodup) (fr : ∀ c ∈ cs, ok V c ∧ c ∉ l) {gs : List Writes} (rm : (room a (slots D V mine)).isSome) (h : Files.enter D V mine a e cs data = .ok gs) : Safe n D V gs (put (Files.tree D) (d ++ [a]) N) := by
  have F := H.fits; have ok1 := fun c m => (H.busy c m).1
  obtain ⟨⟨s, q⟩, hr⟩ := Option.isSome_iff_exists.1 rm
  obtain ⟨X0, Y0, x1, x2, x3, x4⟩ := room_some hr
  -- the same split of the places
  obtain ⟨X, Y, p, pl, hX, hY, hp⟩ : ∃ X Y p, places V mine = X ++ p :: Y ∧ X0 = X.map (fun q => ⟨q.1, q.2, row D q⟩) ∧ Y0 = Y.map (fun q => ⟨q.1, q.2, row D q⟩) ∧ s = ⟨p.1, p.2, row D p⟩ := by
    rw [slots_places] at x1; obtain ⟨X, Z, z1, z2, z3⟩ := List.map_eq_append_iff.1 x1; obtain ⟨p, Y, z4, z5, z6⟩ := List.map_eq_cons_iff.1 z3
    exact ⟨X, Y, p, by rw [z1, z4], z2.symm, z6.symm, z5.symm⟩
  have bf : (X.map (row D)).all live = true := by
    simp only [List.all_map, List.all_eq_true, Function.comp]; intro q m; exact x2 ⟨q.1, q.2, row D q⟩ (by rw [hX]; exact List.mem_map.2 ⟨q, m, rfl⟩)
  have pm : p ∈ places V mine := by rw [pl]; simp
  have pp := H.place pm
  have ps := places_single F mine H.mine_single fun c m => ok1 c (H.mine_sub m)
  have pX : ∀ q ∈ X, q ≠ p := fun q m g => by subst g; rw [pl, List.nodup_append] at ps; exact ps.2.2 q m q (by simp) rfl
  have pY : ∀ q ∈ Y, q ≠ p := fun q m g => by subst g; rw [pl, List.nodup_append, List.nodup_cons] at ps; exact ps.2.1.1 m
  have lf : ∀ x ∈ links cs, x.1 < V.top ∧ x.1 ∉ l := fun x m => ⟨(fr _ (links_fst _ x m)).1.2, (fr _ (links_fst _ x m)).2⟩
  have I := Idle.append (Idle.append (content_idle F ok1 fr data) (table_idle F ok1 rfl H.full (fun _ _ => rfl) lf)) (unknown_idle F ok1)
  have G := ((content_good F (fun c m => (fr c m).1) data).append (table_good F H.full rfl fun x m => (lf x m).1)).append (unknown_good F)
  have Hd : ∀ z : Writes, (∀ w ∈ z, ∃ c, ok V c ∧ c ∉ cs ∧ first V c ≤ w.1 ∧ w.1 < first V c + V.per) → Holds (carry D (content V cs data ++ table D V (links cs) ++ unknown D V ++ z)) V a e cs N := fun z hz =>
    P _ (links cs) (fun x m => (lf x m).1) (by rw [links_nodup]; exact sg) (fun _ m => m) (fun _ m => by simp [m]) (fun _ m => by simp [m]) (fun w m => by
      rcases List.mem_append.1 m with m | m
      · simp only [List.mem_append] at m; grind
      · exact .inr (.inr (.inr (hz w m))))
  -- the row at `p` after a patch in its sector
  have rowp : ∀ {E : Disk}, E p.1 = D p.1 → ∀ q ∈ places V mine, row (set E p.1 (patch (D p.1) (32 * p.2) e)) q = if q = p then e else row E q := fun {E} hE q m => by
    rw [row_set]; by_cases k : q.1 = p.1
    · rw [if_pos k, ent_patch0 (H.full _) pp.2.2.1 (by omega)]; by_cases k2 : q.2 = p.2
      · rw [if_pos k2, if_pos (Prod.ext k k2)]; exact patch_whole (by rw [el]; exact (ent_len (H.full _) pp.2.2.1).symm)
      · rw [if_neg k2, if_neg (fun g => k2 (by rw [g]))]; unfold row; rw [k, hE]
    · rw [if_neg k, if_neg (fun g => k (by rw [g]))]
  have bl : (patch (D p.1) (32 * p.2) e).length = 512 := by rw [patch_len (by rw [H.full]; omega)]; exact H.full _
  -- preparation without another write, then a switch with the sector `b`
  have plain : ∀ {b : List UInt8}, b.length = 512 → (∀ E : Disk, E p.1 = D p.1 → (∀ q ∈ places V mine, E q.1 = D q.1) → row (set E p.1 b) p = e ∧ (∀ q ∈ X, row (set E p.1 b) q = row E q) ∧
      ((live (row E p) = true ∧ counts (row E p) = false ∧ ∀ q ∈ Y, row (set E p.1 b) q = row E q) ∨ (live (row E p) = false ∧ ∀ q, Y.head? = some q → live (row (set E p.1 b) q) = false))) →
      Safe n D V [content V cs data ++ table D V (links cs) ++ unknown D V, [(p.1, b)]] (put (Files.tree D) (d ++ [a]) N) := fun {b} hb R => by
    refine .first (fun D' Q => by obtain ⟨T, _, H', _⟩ := H.idle I G Q; exact ⟨T, H'.sound⟩) ?_
    obtain ⟨T1, l1, H1, m1⟩ := H.idle I G (carry_part D _)
    obtain ⟨S1, S2⟩ := H.idle_same I (carry_part D _)
    have hd := Hd [] (by simp); rw [List.append_nil] at hd
    generalize carry D (content V cs data ++ table D V (links cs) ++ unknown D V) = D1 at *
    obtain ⟨r1, r2, r3⟩ := R D1 (S2 p pm) S2
    have bf1 : (X.map (row D1)).all live = true := by rw [List.map_congr_left fun q m => show row D1 q = row D q by unfold row; rw [S2 q (by rw [pl]; simp [m])]]; exact bf
    obtain ⟨t1, t2⟩ := H1.put_in ha (by rw [rows_move S2]; exact free) pl bf1 hb hd sg (fun c m => ⟨(fr c m).1, fun g => (fr c m).2 ((m1 c).1 g)⟩) r1 r2 r3
    rw [← T1]; exact .only H1.sound t1 t2
  unfold Files.enter at h; dsimp only at h; rw [hr] at h; dsimp only at h
  subst hp; dsimp only at h x4
  by_cases z : (row D p).getD 0 0 = 0
  · rw [if_pos z] at h
    have dead : live (row D p) = false := by unfold live; rw [z]; rfl
    cases Y with
    | nil =>
      rw [hY] at x3; subst x3; simp only [List.map_nil, List.head?_nil, pure, Except.pure, Except.ok.injEq] at h; subst h
      refine plain bl fun E e1 e2 => ⟨by rw [rowp e1 p pm, if_pos rfl], fun q m => by rw [rowp e1 q (by rw [pl]; simp [m]), if_neg (pX q m)], .inr ⟨?_, by simp⟩⟩
      unfold row at dead ⊢; rw [e1]; exact dead
    | cons q Y =>
      rw [hY] at x3; subst x3; simp only [List.map_cons, List.head?_cons] at h
      have qm : q ∈ places V mine := by rw [pl]; simp
      have qX : ∀ r ∈ X, r ≠ q := fun r m g => by subst g; rw [pl, List.nodup_append] at ps; exact ps.2.2 r m r (by simp) rfl
      have dz : ∀ x : List UInt8, live (patch x 0 [0]) = false := fun x => by simp [live, patch]
      rcases next_place F H.mine_single (fun c m => ok1 c (H.mine_sub m)) pl with ⟨n1, n2⟩ | ⟨n1, n2, n3⟩
      · -- the next place is in the same sector
        rw [if_pos n1] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        have q16 := (places_mem.1 qm).2
        have rowq : ∀ {E : Disk}, E p.1 = D p.1 → ∀ r ∈ places V mine, row (set E p.1 (patch (patch (D p.1) (32 * p.2) e) (32 * q.2) [0])) r = if r = q then patch (row E q) 0 [0] else if r = p then e else row E r := fun {E} hE r m => by
          have base := rowp hE r m; rw [row_set] at base ⊢
          by_cases k : r.1 = p.1
          · rw [if_pos k] at base ⊢; rw [ent_patch0 bl q16 (by simp)]; by_cases k2 : r.2 = q.2
            · have rq : r = q := Prod.ext (k.trans n1.symm) k2
              rw [if_pos k2, if_pos rq, ← k2, base, if_neg (pY r (by rw [rq]; simp)), rq]
            · rw [if_neg k2, if_neg (fun g => k2 (by rw [g])), base]
          · rw [if_neg k] at base ⊢; rw [if_neg (fun g => k (by rw [g, n1])), if_neg (fun g => k (by rw [g]))]
        refine plain (by rw [patch_len (by rw [bl]; simp; omega)]; exact bl) fun E e1 e2 => ⟨by rw [rowq e1 p pm, if_neg (fun g => pY q (by simp) g.symm), if_pos rfl], fun r m => by rw [rowq e1 r (by rw [pl]; simp [m]), if_neg (qX r m), if_neg (pX r m)], .inr ⟨?_, fun r k => ?_⟩⟩
        · unfold row at dead ⊢; rw [e1]; exact dead
        · simp only [List.head?_cons, Option.some.injEq] at k; subst k; rw [rowq e1 q qm, if_pos rfl]; exact dz _
      · -- it begins the next sector: that one first
        rw [if_neg n1] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        obtain ⟨⟨c, c1, c2, c3⟩, _⟩ := places_mem.1 qm
        have co := ok1 c (H.mine_sub c1); have qp := H.place qm
        generalize hz : (if (row D q).getD 0 0 = 0 then [] else [(q.1, patch (D q.1) 0 [0])] : Writes) = zs
        have zm : ∀ w ∈ zs, w = (q.1, patch (D q.1) 0 [0]) := fun w m => by
          rw [← hz] at m; split at m
          · simp at m
          · simpa using m
        have z5 : (patch (D q.1) 0 [0]).length = 512 := by rw [patch_len (by rw [H.full]; simp)]; exact H.full _
        have NN : ∀ w ∈ content V cs data ++ table D V (links cs) ++ unknown D V ++ zs, Near D V mine l w := fun w m => by
          rcases List.mem_append.1 m with m | m
          · exact (I w m).near (G w m).2.2
          · rw [zm w m]; exact ⟨by dsimp only; omega, z5, fun c m e => absurd e (qp.2.2.2.1 c (ok1 c m)), fun c m k => qp.2.2.2.2 c (ok1 c m) k⟩
        have front : ∀ D', Part D (content V cs data ++ table D V (links cs) ++ unknown D V ++ zs) D' → ∀ r ∈ X ++ [p], D' r.1 = D r.1 := fun D' Q r m => by
          refine (Q r.1).resolve_right fun g => ?_
          rcases List.mem_append.1 g with g | g
          · obtain ⟨⟨c, c1, c2, c3⟩, _⟩ := places_mem.1 (show r ∈ places V mine by rw [pl]; simp only [List.mem_append, List.mem_singleton, List.mem_cons] at m ⊢; grind)
            exact (I _ g).data c (H.mine_sub c1) ⟨c2, c3⟩
          · have := zm _ g; injection this with g _; exact n3 r m g
        have es : ∀ D', Part D (content V cs data ++ table D V (links cs) ++ unknown D V ++ zs) D' → ends D' V mine = ends D V mine := fun D' Q => ends_dead pl dead fun r m => by unfold row; rw [front D' Q r m]
        refine .first (fun D' Q => by obtain ⟨T, _, H', _⟩ := H.part NN Q (by rw [es D' Q]); exact ⟨T, H'.sound⟩) ?_
        have Q := carry_part D (content V cs data ++ table D V (links cs) ++ unknown D V ++ zs)
        obtain ⟨T1, l1, H1, m1⟩ := H.part NN Q (by rw [es _ Q])
        have hd := Hd zs fun w m => by rw [zm w m]; exact ⟨c, co, fun g => (fr c g).2 (H.mine_sub c1), c2, c3⟩
        -- behind the new entry is an end
        have dq : live (row (carry D (content V cs data ++ table D V (links cs) ++ unknown D V ++ zs)) q) = false := by
          have old : ∀ b, (q.1, b) ∉ content V cs data ++ table D V (links cs) ++ unknown D V := fun b g => (I _ g).data c (H.mine_sub c1) ⟨c2, c3⟩
          by_cases e0 : (row D q).getD 0 0 = 0
          · rw [if_pos e0] at hz; subst hz
            have : carry D (content V cs data ++ table D V (links cs) ++ unknown D V ++ []) q.1 = D q.1 := (Q q.1).resolve_right fun g => old _ (by simpa using g)
            unfold live row at *; rw [this, e0]; rfl
          · rw [if_neg e0] at hz; subst hz
            have g := carry_hit (content V cs data ++ table D V (links cs) ++ unknown D V ++ [(q.1, patch (D q.1) 0 [0])]) D q.1 ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
            have g := (List.mem_append.1 g).resolve_left (old _)
            simp only [List.mem_singleton, Prod.mk.injEq, true_and] at g
            unfold row; rw [g, n2, show (0 : Nat) = 32 * 0 from rfl, ent_patch0 (H.full _) (by omega) (by simp), if_pos rfl]; exact dz _
        have fr1 := front _ Q; have es1 := es _ Q
        generalize carry D (content V cs data ++ table D V (links cs) ++ unknown D V ++ zs) = D1 at *
        have e1 : D1 p.1 = D p.1 := fr1 p (by simp)
        obtain ⟨t1, t2⟩ := H1.put_in ha (by rw [es1]; exact free) pl (by rw [List.map_congr_left fun q m => show row D1 q = row D q by unfold row; rw [fr1 q (by simp [m])]]; exact bf) bl hd sg (fun c m => ⟨(fr c m).1, fun g => (fr c m).2 ((m1 c).1 g)⟩)
          (by rw [rowp e1 p pm, if_pos rfl]) (fun q m => by rw [rowp e1 q (by rw [pl]; simp [m]), if_neg (pX q m)])
          (.inr ⟨by unfold row at dead ⊢; rw [e1]; exact dead, fun r k => by simp only [List.head?_cons, Option.some.injEq] at k; subst k; rw [rowp e1 q qm, if_neg (pY q (by simp))]; exact dq⟩)
        rw [← T1]; exact .only H1.sound t1 t2
  · rw [if_neg z] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have e5 := x4.resolve_left z
    refine plain bl fun E e1 e2 => ⟨by rw [rowp e1 p pm, if_pos rfl], fun q m => by rw [rowp e1 q (by rw [pl]; simp [m]), if_neg (pX q m)], .inl ⟨?_, ?_, fun q m => by rw [rowp e1 q (by rw [pl]; simp [m]), if_neg (pY q m)]⟩⟩
    · unfold row at z ⊢; rw [e1]; simpa [live] using z
    · refine unlisted ?_; unfold row at e5 ⊢; rw [e1]; unfold Dir.listed; rw [e5]; simp
end
end Files
