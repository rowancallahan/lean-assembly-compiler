-- SPDX-License-Identifier: GPL-2.0-only
import Change
/-! # Every write of the library is a whole sector of its range, and never the first one: `Right.inside`, for every disk, also a hostile one -/
namespace Files
open Fat
/-! ## Bytes -/
theorem num_len (k : Nat) : ∀ a, (num k a).length = k := by
  induction k with
  | zero => intro a; rfl
  | succ k ih => intro a; simp [num, ih]
theorem patch_len {b : List UInt8} {i : Nat} {new : List UInt8} (h : i + new.length ≤ b.length) : (patch b i new).length = b.length := by
  simp [patch]; omega
theorem sectors_len (k : Nat) : ∀ data, ∀ b ∈ sectors data k, b.length = 512 := by
  induction k with
  | zero => intro _ b h; simp [sectors] at h
  | succ k ih =>
    intro data b h; rw [sectors, List.mem_cons] at h
    rcases h with rfl | h
    · simp; omega
    · exact ih _ _ h
/-! ## What is good about a group of writes -/
/-- whole sectors of the range, not the first one -/
def Good (n : Nat) (g : Writes) : Prop := ∀ w ∈ g, 0 < w.1 ∧ w.1 < n ∧ w.2.length = 512
theorem Good.append {n g h} (a : Good n g) (b : Good n h) : Good n (g ++ h) := fun w m => (List.mem_append.1 m).elim (a w) (b w)
theorem Good.nil {n} : Good n [] := fun _ m => by simp at m
theorem Good.one {n s b} (h0 : 0 < s) (h1 : s < n) (h2 : b.length = 512) : Good n [(s, b)] := fun w m => by simp at m; subst m; exact ⟨h0, h1, h2⟩
def Full (D : Disk) : Prop := ∀ s, (D s).length = 512
theorem done_full (g : Writes) : ∀ D : Disk, Full D → (∀ w ∈ g, w.2.length = 512) → Full (done D (g.map fun (s, b) => .write s b)) := by
  induction g with
  | nil => intro D h _; exact h
  | cons w g ih =>
    intro D h k; rw [List.map_cons, done]
    refine ih _ (fun s => ?_) fun w m => k w (by simp [m])
    unfold set; split
    · exact k w (by simp)
    · exact h s
theorem carry_full {n D g} (h : Full D) (k : Good n g) : Full (carry D g) := done_full g D h fun w m => (k w m).2.2
/-! ## The volume in its range -/
structure Fits (n : Nat) (D : Disk) (V : Vol) : Prop where
  full : Full D
  table : 0 < V.table
  data : V.data = V.table + le (D 0) 16 1 * le (D 0) 36 4
  top : V.top ≤ le (D 0) 36 4 * 128
  end' : ∀ c, ok V c → first V c + V.per ≤ n
  room : V.data ≤ n
  per : 0 < V.per
  copies : le (D 0) 16 1 ≠ 0
theorem Fits.of {n D V} (hD : Full D) (hV : vol (D 0) = some V) (hs : sound n D V = true) : Fits n D V := by
  unfold sound at hs; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hs
  obtain ⟨⟨⟨⟨a, b⟩, _⟩, _⟩, _⟩ := hs
  unfold vol at hV; dsimp only at hV; split at hV
  case isFalse => simp at hV
  rename_i q; obtain ⟨-, -, -, -, p, d, c0⟩ := q
  unfold total at a
  have pp : 0 < le (D 0) 13 1 := by simp at p; omega
  injection hV with hV; subst hV; dsimp only at b ⊢
  refine ⟨hD, by dsimp only; omega, rfl, ?_, fun c h => ?_, by dsimp only; omega, pp, c0⟩
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  · obtain ⟨h1, h2⟩ := h; unfold first; dsimp only at h2 ⊢; replace h2 := Nat.lt_of_lt_of_le h2 (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
    have h3 : c - 2 + 1 ≤ (le (D 0) 32 4 - (le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4)) / le (D 0) 13 1 := by omega
    have h4 := (Nat.le_div_iff_mul_le pp).1 h3
    rw [Nat.add_mul, Nat.one_mul] at h4; omega
section
variable {n : Nat} {D : Disk} {V : Vol} (F : Fits n D V)
include F
theorem Fits.cluster {c s : Nat} (h : ok V c) (h1 : first V c ≤ s) (h2 : s < first V c + V.per) : 0 < s ∧ s < n := by
  have a := F.end' c h; have b := F.table; have d := F.data; unfold first at *; omega
theorem content_good {cs : List Nat} (h : ∀ c ∈ cs, ok V c) (data : List UInt8) : Good n (content V cs data) := by
  intro w m; obtain ⟨s, b⟩ := w; unfold content at m
  have m1 := (List.of_mem_zip m).1; have m2 := (List.of_mem_zip m).2
  simp only [List.mem_flatMap, List.mem_range'_1] at m1; obtain ⟨c, c1, c2, c3⟩ := m1
  obtain ⟨p, q⟩ := F.cluster (h c c1) c2 c3
  exact ⟨p, q, sectors_len _ _ _ m2⟩
omit F in
theorem fold_len (l : List (Nat × Nat)) : ∀ b : List UInt8, b.length = 512 → (l.foldl (fun b (c, a) => patch b (c % 128 * 4) (num 4 (le b (c % 128 * 4) 4 / 2 ^ 28 * 2 ^ 28 + a))) b).length = 512 := by
  induction l with
  | nil => intro b h; exact h
  | cons x l ih => intro b h; rw [List.foldl_cons]; exact ih _ (by rw [patch_len (by rw [num_len]; omega)]; exact h)
/-- `E` may be the disk after some writes; its first sector is the old one -/
theorem table_good {E : Disk} (h : Full E) (h0 : E 0 = D 0) {new : List (Nat × Nat)} (k : ∀ x ∈ new, x.1 < V.top) : Good n (table E V new) := by
  intro w m; unfold table at m; dsimp only at m; rw [h0] at m
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, List.any_eq_true, beq_iff_eq] at m
  obtain ⟨i, i1, y, ⟨t, ⟨-, x, x1, x2⟩, rfl⟩, rfl⟩ := m
  have a := k x x1; have b := F.top; have c := F.table; have d := F.data; have e := F.room
  have t1 : t < le (D 0) 36 4 := by omega
  have t2 : (i + 1) * le (D 0) 36 4 ≤ le (D 0) 16 1 * le (D 0) 36 4 := Nat.mul_le_mul_right _ i1
  rw [Nat.add_mul, Nat.one_mul] at t2
  refine ⟨by dsimp only; omega, by dsimp only; omega, fold_len _ _ (h _)⟩
theorem unknown_good : Good n (unknown D V) := by
  unfold unknown; dsimp only; split
  · rename_i h; have d := F.data; have e := F.room
    exact .one h.1 (by omega) (by rw [patch_len (by rw [F.full]; simp)]; exact F.full _)
  · exact .nil
omit F in
theorem links_lt {top : Nat} : ∀ (cs : List Nat), (∀ c ∈ cs, c < top) → ∀ x ∈ links cs, x.1 < top
  | [], _, x, m => by simp [links] at m
  | [c], h, x, m => by simp [links] at m; subst m; exact h c (by simp)
  | c :: d :: t, h, x, m => by
    rw [links, List.mem_cons] at m
    rcases m with rfl | m
    · exact h c (by simp)
    · exact links_lt (d :: t) (fun c m => h c (by simp [m])) x m
omit F in
theorem spare_ok {k c : Nat} (h : c ∈ spare D V k) : ok V c := by
  have := List.mem_of_mem_take h; simp only [List.mem_filter, List.mem_range'_1] at this; unfold ok; omega
omit F in
theorem chain_ok (k : Nat) : ∀ c l, chain D V k c = some l → ∀ a ∈ l, ok V a := by
  induction k with
  | zero => intro c l h; rw [chain] at h; split at h <;> simp at h; subst h; simp
  | succ k ih =>
    intro c l h; rw [chain] at h; split at h
    · rename_i o; simp only [Option.map_eq_some_iff] at h; obtain ⟨t, h1, rfl⟩ := h
      intro a m; rcases List.mem_cons.1 m with rfl | m
      · exact o
      · exact ih _ _ h1 a m
    · simp at h
omit F in
theorem own_ok {e l} (h : own D V e = some l) : ∀ a ∈ l, ok V a := by
  unfold own at h; split at h
  · simp at h; subst h; simp
  · split at h
    · split at h <;> simp at h; subst h; simp
    · exact chain_ok _ _ _ h
omit F in
theorem run_ok (k : Nat) : ∀ c l, run D V k c = some l → ∀ a ∈ l, ok V a := by
  induction k with
  | zero => intro c l h; simp [run] at h
  | succ k ih =>
    intro c l h; rw [run] at h; split at h
    · rename_i o; split at h
      · simp at h; subst h; intro a m; simp at m; subst m; exact o
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨t, h1, rfl⟩ := h
        intro a m; rcases List.mem_cons.1 m with rfl | m
        · exact o
        · exact ih _ _ h1 a m
    · simp at h
/-- a place in a directory of the disk -/
def Placed (n : Nat) (s : Slot) : Prop := 0 < s.sector ∧ s.sector < n ∧ s.at' < 16 ∧ s.e.length = 32
theorem slots_good {cs : List Nat} (h : ∀ c ∈ cs, ok V c) : ∀ s ∈ slots D V cs, Placed n s := by
  intro s m; unfold slots at m
  simp only [List.mem_flatMap, List.mem_range'_1, List.mem_map] at m
  obtain ⟨c, c1, t, ⟨t1, t2⟩, ⟨e, i⟩, m, rfl⟩ := m
  obtain ⟨p, q⟩ := F.cluster (h c c1) t1 t2
  have z := List.mem_zipIdx m; simp [entries] at z
  refine ⟨p, q, by dsimp only; omega, ?_⟩
  dsimp only; rw [z.2]; simp [F.full t]; omega
/-! ## The operations -/
theorem place_good {s : Slot} (h : Placed n s) {new : List UInt8} (l : new.length ≤ 32) : Good n [(s.sector, patch (D s.sector) (32 * s.at') new)] := by
  obtain ⟨a, b, c, _⟩ := h
  exact .one a b (by rw [patch_len (by rw [F.full]; omega)]; exact F.full _)
omit F in
theorem points_len {e : List UInt8} (h : e.length = 32) (c z : Nat) : (points e c z).length = 32 := by
  have a : (patch e 20 (num 2 (c / 65536))).length = 32 := by rw [patch_len (by rw [num_len]; omega)]; exact h
  have b : (patch (patch e 20 (num 2 (c / 65536))) 26 (num 2 c)).length = 32 := by rw [patch_len (by rw [num_len]; omega)]; exact a
  unfold points; rw [patch_len (by rw [num_len]; omega)]; exact b
omit F in
theorem fresh_len {a : Name} (h : a.length = 11) (m : UInt8) (c z : Nat) : (fresh a m c z).length = 32 := points_len (by simp [h]) c z
omit F in
theorem carry_zero {g : Writes} (h : Good n g) : carry D g 0 = D 0 := by
  have key : ∀ (g : Writes) (E : Disk), Good n g → done E (g.map fun (s, b) => .write s b) 0 = E 0 := by
    intro g; induction g with
    | nil => intro E _; rfl
    | cons w g ih =>
      intro E h; rw [List.map_cons, done, ih _ fun w m => h w (by simp [m])]
      have := (h w (by simp)).1; unfold set; rw [if_neg (by omega)]
  exact key g D h
omit F in
theorem spare_lt {k : Nat} : ∀ c ∈ spare D V k, c < V.top := fun _ h => (spare_ok h).2
def Groups (n : Nat) (gs : List Writes) : Prop := ∀ g ∈ gs, Good n g
theorem swap_good {s old data gs} (hs : Placed n s) (ho : ∀ c ∈ old, ok V c) (h : swap D V s old data = .ok gs) : Groups n gs := by
  unfold swap at h; dsimp only at h; split at h
  · cases h
  · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have g1 := ((content_good F (fun c => spare_ok (D := D) (V := V) (k := clusters V data.length)) data).append (table_good F F.full rfl (links_lt _ (spare_lt (D := D) (V := V) (k := clusters V data.length))))).append (unknown_good F)
    intro g m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact g1
    · exact place_good F hs (by rw [points_len hs.2.2.2]; omega)
    · exact table_good F (carry_full F.full g1) (carry_zero g1) (by simp only [List.mem_map]; rintro x ⟨c, m, rfl⟩; exact (ho c m).2)
omit F in
theorem room_mem {a l s q} (h : room a l = some (s, q)) : s ∈ l ∧ ∀ t, q = some t → t ∈ l := by
  unfold room at h; dsimp only at h
  simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨s', q', p⟩, h1, h2⟩ := h
  simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
  have m := List.mem_of_mem_head? h1
  rw [List.mem_append] at m
  have m : (s', q', p) ∈ (l.take ((l.takeWhile fun x => x.e.getD 0 0 != 0).length + 1)).zip (((l.drop 1).map some |>.append [none]).zip (none :: l.map some)) := by
    rcases m with m | m
    · exact (List.mem_filter.1 (List.mem_filter.1 m).1).1
    · exact (List.mem_filter.1 m).1
  have m2 := List.of_mem_zip (List.of_mem_zip m).2
  refine ⟨List.mem_of_mem_take (List.of_mem_zip m).1, fun t e => ?_⟩
  subst e; have m3 : some t ∈ (l.drop 1).map some ++ [none] := m2.1
  rcases List.mem_append.1 m3 with q | q
  · obtain ⟨u, u1, u2⟩ := List.mem_map.1 q; cases u2; exact List.mem_of_mem_drop u1
  · simp at q
theorem enter_good {dir a e new data gs} (hd : ∀ c ∈ dir, ok V c) (he : e.length = 32) (hn : ∀ c ∈ new, ok V c) (h : enter D V dir a e new data = .ok gs) : Groups n gs := by
  have P : ∀ cs, (∀ c ∈ cs, ok V c) → Good n (content V cs data ++ table D V (links cs) ++ unknown D V) := fun cs h => ((content_good F h data).append (table_good F F.full rfl (links_lt _ fun c m => (h c m).2))).append (unknown_good F)
  have L := slots_good F hd
  have two : ∀ {x y : Writes}, Good n x → Good n y → Groups n [x, y] := fun a b g m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl
    · exact a
    · exact b
  unfold enter at h; dsimp only at h; split at h
  · rename_i s q hr
    obtain ⟨m1, m2⟩ := room_mem hr
    have S := L s m1; have W := place_good F S (new := e) (by omega)
    split at h
    · split at h
      · rename_i t; have T := L t (m2 t rfl)
        split at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          refine two (P _ hn) (.one S.1 S.2.1 ?_)
          have w := (W (s.sector, patch (D s.sector) (32 * s.at') e) (by simp)).2.2; dsimp only at w
          rw [patch_len (by rw [w]; have := T.2.2.1; simp; omega)]; exact w
        · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          refine two ((P _ hn).append ?_) W
          split
          · exact .nil
          · exact .one T.1 T.2.1 (by rw [patch_len (by rw [F.full]; simp)]; exact F.full _)
      · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact two (P _ hn) W
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact two (P _ hn) W
  · split at h
    · cases h
    · split at h
      · rename_i g new' last hl
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        have G := hn g (by simp); have N : ∀ c ∈ new', ok V c := fun c m => hn c (by simp [m])
        have g1 : Good n ((List.range' (first V g) V.per).map (fun s => (s, if s = first V g then patch (List.replicate 512 0) 0 e else List.replicate 512 (0 : UInt8))) ++ content V new' data ++ table D V (links [g] ++ links new') ++ unknown D V) := by
          refine (((Good.append ?_ (content_good F N data))).append (table_good F F.full rfl ?_)).append (unknown_good F)
          · intro w m; simp only [List.mem_map, List.mem_range'_1] at m; obtain ⟨s, ⟨a, b⟩, rfl⟩ := m
            obtain ⟨p, q⟩ := F.cluster G a b
            refine ⟨p, q, ?_⟩; dsimp only; split
            · rw [patch_len (by simp [he])]; simp
            · simp
          · intro x m; rcases List.mem_append.1 m with m | m
            · exact links_lt [g] (by simpa using G.2) x m
            · exact links_lt _ (fun c m => (N c m).2) x m
        refine two g1 (table_good F (carry_full F.full g1) (carry_zero g1) ?_)
        simp only [List.mem_singleton]; rintro x rfl
        exact (hd last (List.mem_of_getLast? hl)).2
      · cases h
theorem make_good {dir a mark size k data gs} (hd : ∀ c ∈ dir, ok V c) (ha : a.length = 11) (h : make D V dir a mark size k data = .ok gs) : Groups n gs := by
  unfold make at h; dsimp only at h
  generalize (room a (slots D V dir)).isNone = w at h
  cases w <;> simp only [if_true, if_false, Bool.false_eq_true] at h <;> split at h
  · cases h
  · exact enter_good F hd (fresh_len ha _ _ _) (fun c => spare_ok) h
  · cases h
  · exact enter_good F hd (fresh_len ha _ _ _) (fun c => spare_ok) h
/-! ## Entries that go -/
omit F in
theorem kill_len {l : List Slot} (h : ∀ s ∈ l, s.at' < 16) : ∀ b : List UInt8, b.length = 512 → (l.foldl (fun b p => patch b (32 * p.at') [0xE5]) b).length = 512 := by
  induction l with
  | nil => intro b h; exact h
  | cons s l ih =>
    intro b hb; rw [List.foldl_cons]
    exact ih (fun s m => h s (by simp [m])) _ (by have := h s (by simp); rw [patch_len (by rw [hb]; simp; omega)]; exact hb)
theorem without_good {s ps new} (hs : Placed n s) (hp : ∀ p ∈ ps, Placed n p) (l : new.length ≤ 32) : Good n (without D s ps new).1 ∧ Good n (without D s ps new).2 := by
  have k : ∀ i, ∀ p ∈ ps.filter (·.sector = i), p.at' < 16 := fun i p m => (hp p (List.mem_filter.1 m).1).2.2.1
  unfold without; dsimp only
  refine ⟨.one hs.1 hs.2.1 (kill_len (k _) _ ((place_good F hs l) (s.sector, patch (D s.sector) (32 * s.at') new) (by simp)).2.2), fun w m => ?_⟩
  simp only [List.mem_map, List.mem_filter, List.mem_eraseDups] at m
  obtain ⟨i, ⟨⟨p, m, rfl⟩, _⟩, rfl⟩ := m
  exact ⟨(hp p m).1, (hp p m).2.1, kill_len (k _) _ (F.full _)⟩
omit F in
theorem pieces_mem {a l i p} (h : p ∈ pieces a l i) : p ∈ l := by
  unfold pieces at h
  exact List.mem_of_mem_take (List.mem_reverse.1 ((List.takeWhile_prefix _).subset (List.mem_of_mem_take h)))
theorem remove_good {s ps old} (hs : Placed n s) (hp : ∀ p ∈ ps, Placed n p) (ho : ∀ c ∈ old, ok V c) : Groups n (remove D V s ps old) := by
  obtain ⟨a, b⟩ := without_good F hs hp (new := [0xE5]) (by simp)
  intro g m; unfold remove at m; dsimp only at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact unknown_good F
  · exact a
  · exact (table_good F F.full rfl (by simp only [List.mem_map]; rintro x ⟨c, m, rfl⟩; exact (ho c m).2)).append b
/-- append without a new cluster: the sectors lie in the last cluster of the file -/
theorem grown_good {old : List Nat} {data more : List UInt8} {k : Nat} (ho : ∀ c ∈ old, ok V c) (hm : more = [] ∨ 0 < data.length) (hc : clusters V data.length = old.length) (hk : (old.length - 1) * V.per ≤ k) :
    Good n (if more = [] then [] else (List.range' (first V (old.getLastD 0) + (k - (old.length - 1) * V.per)) ((data.length + 511) / 512 - k)).zip (sectors (data.drop (512 * k)) ((data.length + 511) / 512 - k))) := by
  split
  · exact .nil
  · rename_i h; have pos := hm.resolve_left h; have pp := F.per
    have c1 : data.length ≤ old.length * (V.per * 512) := by
      have := Nat.div_add_mod (data.length + V.per * 512 - 1) (V.per * 512); have m := Nat.mod_lt (data.length + V.per * 512 - 1) (show 0 < V.per * 512 by omega)
      unfold clusters at hc; rw [hc, Nat.mul_comm] at this; omega
    have ne : old ≠ [] := by rintro rfl; rw [List.length_nil, Nat.zero_mul] at c1; omega
    have len : 0 < old.length := List.length_pos_iff.2 ne
    have la : ok V (old.getLastD 0) := ho _ (by rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne]; exact List.getLast_mem ne)
    have c2 : (data.length + 511) / 512 ≤ old.length * V.per := by rw [← Nat.mul_assoc] at c1; omega
    have c3 : old.length * V.per = (old.length - 1) * V.per + V.per := by
      conv => lhs; rw [show old.length = old.length - 1 + 1 by omega, Nat.add_mul, Nat.one_mul]
    intro w m; obtain ⟨s, b⟩ := w
    have m1 := (List.of_mem_zip m).1; have m2 := (List.of_mem_zip m).2
    simp only [List.mem_range'_1] at m1
    obtain ⟨p, q⟩ := F.cluster (s := s) la (by omega) (by omega)
    exact ⟨p, q, sectors_len _ _ _ m2⟩
omit F in
theorem fine_len {a : Name} (h : fineB a = true) : a.length = 11 := by unfold fineB at h; simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
omit F in
theorem chain_len (k : Nat) : ∀ c l, chain D V k c = some l → l.length = k := by
  induction k with
  | zero => intro c l h; rw [chain] at h; split at h <;> simp at h; subst h; rfl
  | succ k ih =>
    intro c l h; rw [chain] at h; split at h
    · simp only [Option.map_eq_some_iff] at h; obtain ⟨t, h1, rfl⟩ := h; simp [ih _ _ h1]
    · simp at h
/-- all clusters of a file but the last are full -/
theorem own_full {e : List UInt8} {l : List Nat} (h : own D V e = some l) : (l.length - 1) * V.per ≤ le e 28 4 / 512 := by
  have pp := F.per
  unfold own at h; split at h
  · simp at h; subst h; simp
  · split at h
    · split at h <;> simp at h; subst h; simp
    · rename_i z; rw [chain_len _ _ _ h]
      rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_assoc]
      have := Nat.div_mul_le_self (le e 28 4 + V.per * 512 - 1) (V.per * 512)
      rw [Nat.sub_mul, Nat.one_mul]; omega
theorem longer_good {s old more gs} (hs : Placed n s) (ho : own D V s.e = some old) (h : longer D V s old more = .ok gs) : Groups n gs := by
  unfold longer at h; dsimp only at h; split at h
  · cases h
  · split at h
    · exact swap_good F hs (own_ok ho) h
    · rename_i c; cases h
      have g := grown_good F (own_ok ho) (data := (old.flatMap (Fat.bytes D V)).take (le s.e 28 4) ++ more) (more := more) (k := le s.e 28 4 / 512)
        (by rcases more with _ | ⟨a, t⟩
            · exact .inl rfl
            · exact .inr (by simp; omega)) (by simpa using c) (own_full F ho)
      intro x m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact g
      · exact place_good F hs (by rw [points_len hs.2.2.2]; omega)
omit F in
theorem named_mem {dir a s i} (h : (s, i) ∈ named D V dir a) : s ∈ slots D V dir := by
  have := List.mem_zipIdx (List.mem_filter.1 h).1; rw [this.2.2]
  exact (List.takeWhile_prefix _).subset (List.getElem_mem _)
/-- what `seek` gives lies in the range -/
structure Sought (n : Nat) (D : Disk) (V : Vol) (w : Spot) : Prop where
  a : w.a.length = 11
  dir : ∀ c ∈ w.dir, ok V c
  found : ∀ s i, w.found = some (s, i) → s ∈ slots D V w.dir
omit F in
theorem seek_good {p w} (h : seek D V p = .ok w) : Sought n D V w := by
  unfold seek at h; split at h
  · cases h
  · rename_i q; simp only [not_or, Bool.not_eq_false, List.all_eq_true] at q
    have a : (p.getLastD []).length = 11 := fine_len (q.2 _ (by rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast q.1]; exact List.getLast_mem q.1))
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i dir hr; split at h
        · cases h; exact ⟨a, run_ok _ _ _ hr, by simp⟩
        · rename_i x hx; cases h
          refine ⟨a, run_ok _ _ _ hr, fun s i e => ?_⟩
          cases e; exact named_mem (a := p.getLastD []) (i := i) (by rw [hx]; simp)
        · cases h
theorem writes_good {op w gs} (W : Sought n D V w) (h : writes D V op w = .ok gs) : Groups n gs := by
  have L := slots_good F W.dir
  have P : ∀ i, ∀ p ∈ pieces w.a (slots D V w.dir) i, Placed n p := fun i p m => L p (pieces_mem m)
  unfold writes at h; split at h
  · cases h
  · exact make_good F W.dir W.a h
  · split at h; exact make_good F W.dir W.a h; cases h
  · exact make_good F W.dir W.a h
  · rename_i q s i hf; have S := L s (W.found s i hf)
    unfold renamed at h; split at h
    · cases h
    · rename_i fb; split at h
      · cases h
      · split at h
        · cases h
        · dsimp only at h; cases h
          obtain ⟨a, b⟩ := without_good F S (P i) (new := q.getLastD []) (by rw [fine_len (by simpa using fb)]; omega)
          intro g m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          rcases m with rfl | rfl
          · exact a
          · exact b
  · rename_i s i hf; have S := L s (W.found s i hf); split at h
    · unfold emptied at h; split at h
      · rename_i hr; split at h
        · cases h
        · cases h; exact remove_good F S (P i) (run_ok _ _ _ hr)
      · cases h
    · cases h
  · cases h
  · cases h
  · rename_i s i _ _ _ _ hf; have S := L s (W.found s i hf); split at h
    · cases h
    · split at h
      · cases h
      · rename_i old ho; split at h
        · exact swap_good F S (own_ok ho) h
        · exact longer_good F S ho h
        · cases h; exact remove_good F S (P i) (own_ok ho)
end
theorem orders_mem {gs : List Writes} {s b} (h : .write s b ∈ orders gs) : ∃ g ∈ gs, (s, b) ∈ g := by
  unfold orders at h; simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_singleton, List.mem_filter] at h
  obtain ⟨g, ⟨g1, _⟩, m⟩ := h
  rcases m with ⟨⟨s', b'⟩, m, e⟩ | m
  · cases e; exact ⟨g, g1, m⟩
  · cases m
/-- **(3)** Every write is a whole sector of the range, and not the first one. For every disk whose sectors have 512 bytes, and every operation. -/
theorem inside (n : Nat) (D : Disk) (op : Op) (os : List Order) (s : Nat) (b : List UInt8) (hD : ∀ i, (D i).length = 512) (h : change n D op = .ok os) (m : .write s b ∈ os) : (0 < s) ∧ (s < n) ∧ (b.length = 512) := by
  have key : ∃ V w gs, vol (D 0) = some V ∧ sound n D V = true ∧ seek D V op.path = .ok w ∧ writes D V op w = .ok gs ∧ os = orders gs := by
    unfold change at h; split at h
    · cases h
    · split at h
      · cases h
      · rename_i V hV; split at h
        · cases h
        · split at h
          · cases h
          · rename_i hs; split at h
            · cases h
            · split at h
              · cases h
              · rename_i w hw; split at h
                · cases h
                · rename_i gs hg; cases h; exact ⟨V, w, gs, hV, by simpa using hs, hw, hg, rfl⟩
  obtain ⟨V, w, gs, h1, h2, h3, h4, rfl⟩ := key
  have F := Fits.of hD h1 h2
  obtain ⟨g, g1, g2⟩ := orders_mem m
  exact writes_good F (seek_good h3) h4 g g1 _ g2
/-! ## The assumptions can be met: a disk of 6 sectors with an empty root, and `write A.TXT` with one byte. The kernel computes it -/
/-- first sector: 1 sector in a cluster, 1 in front of the table, 1 table of 1 sector, 6 in all, the root at cluster 2; then the table, in which cluster 2 is an end; then zeros -/
def tiny : Disk := fun s =>
  if s = 0 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 1] ++ List.replicate 15 0 ++ num 4 6 ++ num 4 1 ++ List.replicate 4 0 ++ num 4 2 ++ List.replicate 462 0 ++ [0x55, 0xAA]
  else if s = 1 then num 4 0x0FFFFFF8 ++ num 4 0x0FFFFFFF ++ num 4 0x0FFFFFFF ++ List.replicate 500 0
  else List.replicate 512 0
theorem tiny_full : ∀ i, (tiny i).length = 512 := by
  intro i; unfold tiny; split
  · decide +kernel
  · split
    · decide +kernel
    · exact List.length_replicate
/-- it is not refused, and there are three writes (0 stands for a flush): the content, the table, then the entry; and `inside` speaks of them -/
theorem tiny_works : (match change 6 tiny (.write [[65, 32, 32, 32, 32, 32, 32, 32, 84, 88, 84]] [66]) with
    | .ok os => os.map fun o => match o with | .write s _ => s | .flush => 0
    | .error _ => []) = [3, 1, 0, 2, 0] := by decide +kernel
end Files
