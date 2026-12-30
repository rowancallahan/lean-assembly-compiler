-- SPDX-License-Identifier: GPL-2.0-only
import Here
/-! # What the prepared clusters hold: the numbers in the table, the chain, the bytes. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
/-! ## Numbers in bytes -/
theorem le_num (n : Nat) : ∀ (a i : Nat) (b : List UInt8), (∀ j < n, b.getD (i + j) 0 = (num n a).getD j 0) → le b i n = a % 256 ^ n := by
  induction n with
  | zero => intro a i b _; simp [le, Nat.mod_one]
  | succ n ih =>
    intro a i b h; rw [le, ih (a / 256) (i + 1) b fun j k => by have := h (j + 1) (by omega); rw [show i + 1 + j = i + (j + 1) by omega, this]; simp [num]]
    have := h 0 (by omega); simp only [Nat.add_zero, num, List.getD_cons_zero] at this
    rw [this, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]; simp
theorem patch_in {b new : List UInt8} {i j : Nat} (h : i + new.length ≤ b.length) (k : j < new.length) : (patch b i new).getD (i + j) 0 = new.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, patch_at h, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
theorem le_patch {b : List UInt8} {i n a : Nat} (h : i + n ≤ b.length) : le (patch b i (num n a)) i n = a % 256 ^ n :=
  le_num n a i _ fun j k => patch_in (by rw [num_len]; exact h) (by rw [num_len]; exact k)
theorem le_other {b new : List UInt8} {i j n : Nat} (h : i + new.length ≤ b.length) (o : j + n ≤ i ∨ i + new.length ≤ j) : le (patch b i new) j n = le b j n :=
  le_same n _ fun k k1 k2 => patch_get h (by omega)
/-- a new number in a sector of the table -/
theorem fold_hit (l : List (Nat × Nat)) : ∀ (b : List UInt8) (c a : Nat), b.length = 512 → (c, a) ∈ l → a < 2 ^ 28 → (l.map fun x => x.1 % 128).Nodup →
    le (l.foldl (fun b (c, a) => patch b (c % 128 * 4) (num 4 (le b (c % 128 * 4) 4 / 2 ^ 28 * 2 ^ 28 + a))) b) (c % 128 * 4) 4 % 2 ^ 28 = a := by
  induction l with
  | nil => intro b c a _ m; simp at m
  | cons x l ih =>
    intro b c a h m z s; rw [List.map_cons, List.nodup_cons] at s; rw [List.foldl_cons]
    have pl : (patch b (x.1 % 128 * 4) (num 4 (le b (x.1 % 128 * 4) 4 / 2 ^ 28 * 2 ^ 28 + x.2))).length = 512 := by rw [patch_len (by rw [num_len]; omega)]; exact h
    rcases List.mem_cons.1 m with e | m
    · subst e; rw [fold_keep _ _ c pl fun y my e => s.1 (List.mem_map.2 ⟨y, my, e⟩), le_patch (by omega)]; omega
    · exact ih _ c a pl m z s.2
theorem links_nodup : ∀ cs : List Nat, (links cs).map (·.1) = cs
  | [] => rfl
  | [_] => rfl
  | c :: d :: t => by rw [links, List.map_cons, links_nodup (d :: t)]
/-! ## A sector that was written -/
theorem carry_hit (g : Writes) : ∀ (D : Disk) (i : Nat), (∃ b, (i, b) ∈ g) → (i, carry D g i) ∈ g := by
  have key : ∀ (g : Writes) (D : Disk) (i : Nat), (∃ b, (i, b) ∈ g) → (i, done D (g.map fun (s, b) => .write s b) i) ∈ g := by
    intro g; induction g with
    | nil => rintro D i ⟨b, m⟩; simp at m
    | cons w g ih =>
      rintro D i ⟨b, m⟩; obtain ⟨s, x⟩ := w; simp only [List.map_cons, done]
      by_cases q : ∃ b, (i, b) ∈ g
      · exact List.mem_cons_of_mem _ (ih _ i q)
      · have e : i = s := by rcases List.mem_cons.1 m with e | m
                             · injection e
                             · exact absurd ⟨b, m⟩ q
        subst e
        have : done (set D i x) (g.map fun (s, b) => .write s b) i = set D i x i := ((carry_part (set D i x) g) i).resolve_right fun m => q ⟨_, m⟩
        rw [this]; simp [set]
  exact key g
section
variable {n : Nat} {D : Disk} {V : Vol} (F : Fits n D V)
include F
/-- in the table, for a cluster: the sector in the first copy, which is the one that is read -/
theorem table_first {E : Disk} (h0 : E 0 = D 0) (hE : Full E) {new : List (Nat × Nat)} (k : ∀ x ∈ new, x.1 < V.top) (s : (new.map (·.1)).Nodup) {c : Nat} {b : List UInt8} (hc : c < V.top) (m : (V.table + c / 128, b) ∈ table E V new) :
    ∀ a, (c, a) ∈ new → a < 2 ^ 28 → le b (c % 128 * 4) 4 % 2 ^ 28 = a := by
  intro a ma za; unfold table at m; dsimp only at m; rw [h0] at m
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, List.any_eq_true, beq_iff_eq] at m
  obtain ⟨i, i1, y, ⟨t, ⟨-, x, x1, x2⟩, rfl⟩, e⟩ := m
  injection e with e1 e2
  have b1 := F.top
  have t0 := k x x1
  have t1 : t < le (D 0) 36 4 := by omega
  have i0 : i = 0 := by
    rcases Nat.eq_zero_or_pos i with z | z
    · exact z
    · have := Nat.mul_le_mul_right (le (D 0) 36 4) z; omega
  subst i0
  have td : t = c / 128 := by omega
  subst td; rw [← e2]
  refine fold_hit _ _ c a (hE _) (List.mem_filter.2 ⟨ma, by simp⟩) za ?_
  have s2 := s.sublist ((List.filter_sublist (p := fun x : Nat × Nat => x.1 / 128 == c / 128)).map (·.1))
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at s2 ⊢
  refine s2.imp_of_mem fun {x y} mx my h e => ?_
  have mx := (List.mem_filter.1 mx).2; have my := (List.mem_filter.1 my).2; simp only [beq_iff_eq] at mx my
  apply h; have := Nat.div_add_mod x.1 128; have := Nat.div_add_mod y.1 128; rw [mx] at *; rw [my] at *; omega
/-- the writes of `table` lie in the table -/
theorem table_place {new : List (Nat × Nat)} (k : ∀ x ∈ new, x.1 < V.top) {w : Nat × List UInt8} (m : w ∈ table D V new) : V.table ≤ w.1 ∧ w.1 < V.table + le (D 0) 16 1 * le (D 0) 36 4 := by
  unfold table at m; dsimp only at m
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, List.any_eq_true, beq_iff_eq] at m
  obtain ⟨i, i1, y, ⟨t, ⟨-, x, x1, x2⟩, rfl⟩, rfl⟩ := m
  have a := k x x1; have b := F.top
  have t2 : (i + 1) * le (D 0) 36 4 ≤ le (D 0) 16 1 * le (D 0) 36 4 := Nat.mul_le_mul_right _ i1
  rw [Nat.add_mul, Nat.one_mul] at t2; dsimp only; omega
theorem table_has {E : Disk} (h0 : E 0 = D 0) {new : List (Nat × Nat)} {x : Nat × Nat} (m : x ∈ new) (k : x.1 < V.top) : ∃ b, (V.table + x.1 / 128, b) ∈ table E V new := by
  unfold table; dsimp only; rw [h0]; simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, List.any_eq_true, beq_iff_eq]
  exact ⟨_, 0, Nat.pos_of_ne_zero F.copies, _, ⟨x.1 / 128, ⟨by omega, x, m, rfl⟩, rfl⟩, by simp; rfl⟩
/-- **The new numbers are there**, if nothing else of the group is in this sector -/
theorem carry_after {E : Disk} (h0 : E 0 = D 0) (hE : Full E) {new : List (Nat × Nat)} (k : ∀ x ∈ new, x.1 < V.top) (s : (new.map (·.1)).Nodup) {g : Writes} {G : Disk} {c a : Nat} (m : (c, a) ∈ new) (za : a < 2 ^ 28)
    (sub : table E V new ⊆ g) (only : ∀ b, (V.table + c / 128, b) ∈ g → (V.table + c / 128, b) ∈ table E V new) : Fat.after (carry G g) V c = a := by
  obtain ⟨b, h⟩ := table_has F h0 m (k _ m)
  have := only _ (carry_hit g G _ ⟨b, sub h⟩)
  exact table_first F h0 hE k s (k _ m) this a m za
/-- the sectors of clusters, each once -/
theorem sectors_single : ∀ (cs : List Nat), cs.Nodup → (∀ c ∈ cs, ok V c) → (cs.flatMap fun c => List.range' (first V c) V.per).Nodup
  | [], _, _ => by simp
  | c :: cs, h, k => by
    have h := List.nodup_cons.1 h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨List.nodup_range' .., sectors_single cs h.2 fun c m => k c (by simp [m]), ?_⟩
    rintro x m y m' rfl
    simp only [List.mem_flatMap, List.mem_range'_1] at m m'; obtain ⟨e, e1, e2⟩ := m'
    have := F.apart (k c (by simp)) (k e (by simp [e1])) m.1 m.2 e2.1 e2.2
    exact h.1 (this ▸ e1)
omit F in
theorem sectors_length (k : Nat) : ∀ data, (sectors data k).length = k := by
  induction k with
  | zero => intro _; rfl
  | succ k ih => intro d; simp [sectors, ih]
omit F in
theorem sectors_flat (k : Nat) : ∀ data, data.length ≤ k * 512 → (sectors data k).flatten.take data.length = data := by
  induction k with
  | zero => intro d h; have : d = [] := List.length_eq_zero_iff.1 (by omega); subst this; rfl
  | succ k ih =>
    intro d h; rw [sectors, List.flatten_cons]
    by_cases q : d.length ≤ 512
    · rw [List.take_of_length_le q, List.append_assoc, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    · have l : (d.take 512 ++ List.replicate (512 - d.length) (0 : UInt8)) = d.take 512 := by rw [show 512 - d.length = 0 by omega]; simp
      have I := ih (d.drop 512) (by simp; omega)
      rw [l, List.take_append, List.take_of_length_le (by simp; omega)]
      have : d.length - (d.take 512).length = (d.drop 512).length := by simp; omega
      rw [this, I, List.take_append_drop]
omit F in
theorem map_zip {A B : Type} (f : A → B) : ∀ (a : List A) (b : List B), a.length = b.length → (∀ x ∈ a.zip b, f x.1 = x.2) → a.map f = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, l, h => by rw [List.map_cons, h (x, y) (by simp), map_zip f a b (by simpa using l) fun z m => h z (by simp [m])]
  | [], _ :: _, l, _ => by simp at l
  | _ :: _, [], l, _ => by simp at l
omit F in
theorem flat_range {V : Vol} : ∀ cs : List Nat, (cs.flatMap fun c => List.range' (first V c) V.per).length = cs.length * V.per
  | [] => by simp
  | c :: cs => by rw [List.flatMap_cons, List.length_append, flat_range cs, List.length_range', List.length_cons, Nat.add_mul]; omega
omit F in
theorem zip_fst {A B : Type} : ∀ (a : List A) (b : List B), a.Nodup → ∀ x y y', (x, y) ∈ a.zip b → (x, y') ∈ a.zip b → y = y'
  | [], _, _, _, _, _, m, _ => by simp at m
  | _ :: _, [], _, _, _, _, m, _ => by simp at m
  | p :: a, q :: b, h, x, y, y', m, m' => by
    have h := List.nodup_cons.1 h
    rw [List.zip_cons_cons, List.mem_cons] at m m'; rcases m with e | m <;> rcases m' with e' | m'
    · injection e with _ e; injection e' with _ e'; rw [e, e']
    · injection e with e _; exact absurd (e ▸ (List.of_mem_zip m').1) h.1
    · injection e' with e' _; exact absurd (e' ▸ (List.of_mem_zip m).1) h.1
    · exact zip_fst a b h.2 x y y' m m'
/-- **The content is there**, if nothing else of the group is in these clusters -/
theorem carry_content {cs : List Nat} (s : cs.Nodup) (k : ∀ c ∈ cs, ok V c) {data : List UInt8} (z : data.length ≤ cs.length * V.per * 512) {g : Writes} {G : Disk} (sub : content V cs data ⊆ g)
    (only : ∀ c ∈ cs, ∀ i b, first V c ≤ i → i < first V c + V.per → (i, b) ∈ g → (i, b) ∈ content V cs data) : (cs.flatMap (Fat.bytes (carry G g) V)).take data.length = data := by
  have e : cs.flatMap (Fat.bytes (carry G g) V) = ((cs.flatMap fun c => List.range' (first V c) V.per).map (carry G g)).flatten := by
    rw [List.map_flatMap, ← List.flatMap_id, List.flatMap_assoc]; congr 1; funext c; unfold Fat.bytes; rw [List.flatMap_id, List.flatMap_def]
  rw [e, map_zip _ _ (sectors data (cs.length * V.per)) (by rw [flat_range, sectors_length]) fun x m => ?_]
  · exact sectors_flat _ _ z
  · obtain ⟨i, b⟩ := x; dsimp only
    have m1 := (List.of_mem_zip m).1; simp only [List.mem_flatMap, List.mem_range'_1] at m1; obtain ⟨c, c1, c2, c3⟩ := m1
    exact zip_fst _ _ (sectors_single F cs s k) _ _ _ (only c c1 i _ c2 c3 (carry_hit g G i ⟨b, sub m⟩)) m
end
/-- **The chain**, from its links -/
theorem links_chain {E : Disk} {V : Vol} (ht : V.top ≤ 0x0FFFFFF7) : ∀ cs : List Nat, cs ≠ [] → (∀ c ∈ cs, ok V c) → (∀ x ∈ links cs, Fat.after E V x.1 = x.2) → chain E V cs.length (cs.headD 0) = some cs
  | [], h, _, _ => absurd rfl h
  | [c], _, k, a => by
    have := a (c, 0x0FFFFFFF) (by simp [links]); dsimp only at this
    rw [List.length_singleton, List.headD_cons, chain, if_pos (k c (by simp)), this, chain, if_pos (by omega)]; rfl
  | c :: d :: t, _, k, a => by
    have := a (c, d) (by simp [links]); dsimp only at this
    have I := links_chain ht (d :: t) (by simp) (fun c m => k c (by simp [m])) fun x m => a x (by simp [links, m])
    rw [List.length_cons, List.headD_cons, chain, if_pos (k c (by simp)), this]; rw [List.headD_cons] at I; rw [I]; rfl
theorem links_snd {V : Vol} (ht : V.top ≤ 0x0FFFFFF7) : ∀ cs : List Nat, (∀ c ∈ cs, ok V c) → ∀ x ∈ links cs, x.2 < 2 ^ 28
  | [], _, x, m => by simp [links] at m
  | [c], _, x, m => by simp [links] at m; subst m; show 0x0FFFFFFF < 2 ^ 28; decide
  | c :: d :: t, k, x, m => by
    rw [links, List.mem_cons] at m; rcases m with rfl | m
    · have := (k d (by simp)).2; dsimp only; omega
    · exact links_snd ht (d :: t) (fun c m => k c (by simp [m])) x m
end Files
