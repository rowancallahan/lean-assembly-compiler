-- SPDX-License-Identifier: GPL-2.0-only
import Filled
/-! # The three kinds of groups: writes that change nothing that counts, the switch in one sector, and what the switch makes of the tree. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
/-- a write that leaves the numbers of the clusters in use, and touches of their sectors only those of the directory in view -/
structure Near (D : Disk) (V : Vol) (mine l : List Nat) (w : Nat × List UInt8) : Prop where
  boot : w.1 ≠ 0
  full : w.2.length = 512
  table : ∀ c ∈ l, w.1 = V.table + c / 128 → le w.2 (c % 128 * 4) 4 % 2 ^ 28 = Fat.after D V c
  data : ∀ c ∈ l, c ∉ mine → ¬(first V c ≤ w.1 ∧ w.1 < first V c + V.per)
theorem Idle.near {D V mine l w} (h : Idle D V l w) (f : w.2.length = 512) : Near D V mine l w := ⟨h.boot, f, h.table, fun c m _ => h.data c m⟩
section
variable {n : Nat} {D D' : Disk} {V : Vol} {d : Path} {t : Nat} {mine l : List Nat}
theorem part_full {g : Writes} (F : Full D) (h : ∀ w ∈ g, w.2.length = 512) (P : Part D g D') : Full D' := fun s => by
  rcases P s with e | m
  · rw [e]; exact F s
  · exact h _ m
/-- **Any part of a group of such writes**, if the same entries count -/
theorem Here.part (H : Here n D V d t mine l) {g : Writes} (h : ∀ w ∈ g, Near D V mine l w) (P : Part D g D') (e : (ends D' V mine).filter counts = (ends D V mine).filter counts) :
    Files.tree D' = Files.tree D ∧ ∃ l', Here n D' V d t mine l' ∧ ∀ a, a ∈ l' ↔ a ∈ l := by
  have aft : ∀ c ∈ l, Fat.after D' V c = Fat.after D V c := fun c m => by
    rcases P (V.table + c / 128) with q | q
    · unfold Fat.after; rw [q]
    · exact (h _ q).table c m rfl
  exact H.still (part_full H.full (fun w m => (h w m).full) P) ((P 0).resolve_right fun m => (h _ m).boot rfl) aft
    (fun c m k => ⟨aft c m, fun s a b => (P s).resolve_right fun w => (h _ w).data c m k ⟨a, b⟩⟩) e
/-- sectors of clusters in use stay, if all writes are idle -/
theorem idle_sector {g : Writes} (h : ∀ w ∈ g, Idle D V l w) (P : Part D g D') {c s : Nat} (m : c ∈ l) (a : first V c ≤ s) (b : s < first V c + V.per) : D' s = D s := (P s).resolve_right fun w => (h _ w).data c m ⟨a, b⟩
theorem ends_same {cs : List Nat} (h : ∀ q ∈ places V cs, row D' q = row D q) : ends D' V cs = ends D V cs := by unfold ends; rw [List.map_congr_left h]
/-- **Any part of a group of writes that nobody sees** -/
theorem Here.idle (H : Here n D V d t mine l) {g : Writes} (h : ∀ w ∈ g, Idle D V l w) (G : Good n g) (P : Part D g D') :
    Files.tree D' = Files.tree D ∧ ∃ l', Here n D' V d t mine l' ∧ ∀ a, a ∈ l' ↔ a ∈ l := by
  refine H.part (fun w m => (h w m).near (G w m).2.2) P ?_
  rw [ends_same fun q m => ?_]
  obtain ⟨⟨c, c1, c2, c3⟩, _⟩ := places_mem.1 m
  unfold row; rw [idle_sector h P (H.mine_sub c1) c2 c3]
/-! ## One sector of the directory -/
theorem Here.place (H : Here n D V d t mine l) {p : Nat × Nat} (m : p ∈ places V mine) : 0 < p.1 ∧ p.1 < n ∧ p.2 < 16 ∧ (∀ c, ok V c → p.1 ≠ V.table + c / 128) ∧ ∀ c, ok V c → c ∉ mine → ¬(first V c ≤ p.1 ∧ p.1 < first V c + V.per) := by
  obtain ⟨⟨c, c1, c2, c3⟩, i⟩ := places_mem.1 m
  have o := (H.busy c (H.mine_sub c1)).1; have F := H.fits; have k := F.cluster o c2 c3
  refine ⟨k.1, k.2, i, fun e he q => ?_, fun e he ne q => ne (F.apart o he c2 c3 q.1 q.2 ▸ c1)⟩
  have a := F.behind c; have b := F.top; have c0 := Nat.mul_le_mul_right (le (D 0) 36 4) (Nat.pos_of_ne_zero F.copies); have := he.2; omega
theorem row_set {D : Disk} {s : Nat} {b : List UInt8} (q : Nat × Nat) : row (set D s b) q = if q.1 = s then ent b q.2 else row D q := by
  unfold row set; split <;> rfl
theorem Here.sector (H : Here n D V d t mine l) {p : Nat × Nat} (m : p ∈ places V mine) {b : List UInt8} (hb : b.length = 512) :
    Full (set D p.1 b) ∧ set D p.1 b 0 = D 0 ∧ (∀ c, ok V c → Fat.after (set D p.1 b) V c = Fat.after D V c) ∧ ∀ c, ok V c → c ∉ mine → Keep D (set D p.1 b) V c := by
  obtain ⟨a, _, _, d1, d2⟩ := H.place m
  have aft : ∀ c, ok V c → Fat.after (set D p.1 b) V c = Fat.after D V c := fun c o => by unfold Fat.after set; rw [if_neg (Ne.symm (d1 c o))]
  refine ⟨fun s => ?_, by unfold set; rw [if_neg (by omega)], aft, fun c o k => ⟨aft c o, fun s s1 s2 => ?_⟩⟩
  · unfold set; split
    · exact hb
    · exact H.full s
  · unfold set; rw [if_neg]; rintro rfl; exact d2 c o k ⟨s1, s2⟩
/-- what a step gives: again a sound disk; `gone` are free now, `come` are in use; and all paths but those through the names in `ns` are the same -/
def Stepped (n : Nat) (D D' : Disk) (V : Vol) (d : Path) (t : Nat) (mine' l gone come : List Nat) (ns : List Name) : Prop :=
  ∃ l', Here n D' V d t mine' l' ∧ (∀ a, a ∈ l' ↔ (a ∈ l ∧ a ∉ gone) ∨ a ∈ come) ∧ ∀ p, (¬ d <+: p ∨ ∃ a r, p = d ++ a :: r ∧ a ∉ ns) → tree D' p = tree D p
/-- **The switch in one sector of the directory**: `old` becomes `new` -/
theorem Here.switch (H : Here n D V d t mine l) {p : Nat × Nat} (m : p ∈ places V mine) {b : List UInt8} (hb : b.length = 512) {P old new Q fO fN kO lO kN lN}
    (e : (ends D V mine).filter counts = P ++ old ++ Q) (e' : (ends (set D p.1 b) V mine).filter counts = P ++ new ++ Q)
    (o1 : old.mapM (own D V) = some fO) (o2 : Kin D V (subs old) kO lO) (n1 : new.mapM (own D V) = some fN) (n2 : Kin D V (subs new) kN lN)
    (s : (fN.flatten ++ lN).Nodup) (c : ∀ a ∈ fN.flatten ++ lN, a ∈ fO.flatten ++ lO ∨ a ∉ l) {ns : List Name} (h1 : ∀ e ∈ old, e.take 11 ∈ ns) (h2 : ∀ e ∈ new, e.take 11 ∈ ns) :
    Stepped n D (set D p.1 b) V d t mine l (fO.flatten ++ lO) (fN.flatten ++ lN) ns := by
  obtain ⟨S1, S2, S3, S4⟩ := H.sector m hb
  have r' : Files.run (set D p.1 b) V 4096 t = some mine := run_same _ _ _ H.run fun c m => S3 c (H.busy c (H.mine_sub m)).1
  -- the clusters of the old entries are not those of the directory
  have ap : ∀ a ∈ fO.flatten ++ lO, a ∉ mine := fun a m' q => by
    obtain ⟨_, _, files, kk, lk, _, s, g1, g2, rfl⟩ := H.at
    rw [e] at g1 g2; rw [subs_append, subs_append] at g2
    obtain ⟨x, fQ, x1, x2, rfl⟩ := (mapM_append _ _ _ _).1 g1
    obtain ⟨fP, y, y1, y2, rfl⟩ := (mapM_append _ _ _ _).1 x1
    have := y2.symm.trans o1; injection this with e; subst e
    obtain ⟨_, _, _, _, z1, _, rfl, rfl⟩ := Kin.split _ g2
    obtain ⟨_, _, _, _, _, u2, rfl, rfl⟩ := Kin.split _ z1
    obtain ⟨rfl, rfl⟩ := u2.det o2
    have cnt := List.nodup_iff_count.1 (H.single.sublist s) a
    simp only [List.count_append, List.flatten_append] at cnt
    have := List.count_pos_iff.2 m'; have := List.count_pos_iff.2 q; simp only [List.count_append] at *; omega
  have apN : ∀ a ∈ fN.flatten ++ lN, a ∉ mine := fun a m' q => (c a m').elim (fun g => ap a g q) fun g => g (H.mine_sub q)
  have T : Turn D (set D p.1 b) V t P old new Q mine mine fO fN kO lO kN lN := by
    refine ⟨H.run, ⟨_, all_rows _ _ _ H.run, e⟩, o1, o2, r', ⟨_, all_rows _ _ _ r', e'⟩, ?_, ?_⟩
    · refine mapM_same _ _ _ _ n1 fun x _ f _ o => own_same o fun a m => S3 a (own_ok o a m)
    · exact n2.same fun a m' => S4 a (n2.busy a m').1 (apN a (by simp [m']))
  obtain ⟨l', H', m1, _, L⟩ := H.turn T S1 S2 (fun a m' k => S4 a (H.busy a m').1 fun q => k (by simp [q]))
    (by rw [List.append_assoc, List.nodup_append]; exact ⟨H.mine_single, s, fun a m1 b m2 e => apN b m2 (e ▸ m1)⟩)
    (fun a m' => by
      rw [List.append_assoc, List.mem_append] at m' ⊢
      rcases m' with m' | m'
      · exact .inl (.inl m')
      · exact (c a m').imp .inr id)
  refine ⟨l', H', fun a => ?_, fun p h => L p (h.imp_right ?_)⟩
  · have x := ap a; have y := H.mine_sub (a := a); rw [m1 a]; simp only [List.mem_append] at x ⊢; grind
  · rintro ⟨a, r, x, y⟩; exact ⟨a, r, x, fun e m z => y (z ▸ h1 e m), fun e m z => y (z ▸ h2 e m)⟩
/-! ## The tree at the changed name -/
/-- what is at a name and below it, from the entries with this name -/
theorem Here.tree_name (H : Here n D V d t mine l) {a : Name} (ha : a ∉ dots) {es} (h : those a ((ends D V mine).filter counts) = es) (r : Path) : Files.tree D (d ++ a :: r) = if ∃ x ∈ r, x ∈ dots then none else
    match es with
    | [e] => if isDir e then look D V r (cluster e) else if r = [] then some (.file (body D V e)) else none
    | _ => none := by
  rw [H.tree_in, look_cons (all_rows _ _ _ H.run), h]; congr 1; simp [ha]
/-- **Only one name changes** -/
theorem put_tree {T T' : Tree} {d : Path} {a : Name} {X : Option Node} (L : ∀ p, (¬ d <+: p ∨ ∃ b r, p = d ++ b :: r ∧ b ∉ [a]) → T' p = T p) (h0 : T' d = T d) (h1 : T' (d ++ [a]) = X) (h2 : ∀ b r, T' (d ++ a :: b :: r) = T (d ++ a :: b :: r)) :
    T' = put T (d ++ [a]) X := by
  funext p; unfold put; split
  · rename_i e; rw [e, h1]
  · rename_i ne; by_cases h : d <+: p
    · obtain ⟨r, rfl⟩ := h; match r with
      | [] => simpa using h0
      | [b] => exact L _ (.inr ⟨b, [], rfl, by rintro m; simp at m; subst m; exact ne rfl⟩)
      | b :: c :: r =>
        by_cases q : b = a
        · subst q; exact h2 c r
        · exact L _ (.inr ⟨b, c :: r, rfl, by simpa using q⟩)
    · exact L _ (.inl h)
/-- the directory in view is one -/
theorem Here.tree_dir (H : Here n D V d t mine l) : Files.tree D d = some .dir := by
  have := H.tree_in []; rw [List.append_nil] at this; rw [this]; simp [look]
end
end Files
