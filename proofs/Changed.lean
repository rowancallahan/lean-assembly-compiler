-- SPDX-License-Identifier: GPL-2.0-only
import InPlace
/-! # Operations on an entry that is there: it goes, gets another name, or gets new content. Wherever it stops: the old tree or the new one, and a sound disk. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
/-- wherever these groups stop: the old tree or the new one, and a sound disk; and at the end it is the new one -/
def Safe (n : Nat) (D : Disk) (V : Vol) (gs : List Writes) (T : Tree) : Prop :=
  (∀ D', Halts D gs D' → (tree D' = tree D ∨ tree D' = T) ∧ sound n D' V = true) ∧ tree (gs.foldl carry D) = T
theorem Safe.first {n D V g gs T} (h : ∀ D', Part D g D' → tree D' = tree D ∧ sound n D' V = true) (r : Safe n (carry D g) V gs T) : Safe n D V (g :: gs) T := by
  have e := (h _ (carry_part D g)).1
  refine ⟨fun D' s => ?_, r.2⟩
  rcases s with s | s
  · exact ⟨.inl (h D' s).1, (h D' s).2⟩
  · have := r.1 D' s; rw [e] at this; exact this
theorem carry_one (D : Disk) (s : Nat) (b : List UInt8) : carry D [(s, b)] = set D s b := rfl
theorem part_one {D D' : Disk} {s b} (h : Part D [(s, b)] D') : D' = D ∨ D' = set D s b := by
  by_cases q : D' s = D s
  · left; funext i; rcases h i with e | m
    · exact e
    · simp only [List.mem_singleton, Prod.mk.injEq] at m; rw [m.1]; exact q
  · right; funext i; unfold set; split
    · rename_i e; subst e; rcases h i with e | m
      · exact absurd e q
      · simp only [List.mem_singleton, Prod.mk.injEq] at m; exact m.2
    · rename_i ne; exact (h i).resolve_right fun m => ne (by simp only [List.mem_singleton, Prod.mk.injEq] at m; exact m.1)
/-- the switch, and one group that cleans up -/
theorem Safe.last {n D V s b g T} (h0 : sound n D V = true) (h1 : tree (set D s b) = T) (h : ∀ D', Part (set D s b) g D' → tree D' = tree (set D s b) ∧ sound n D' V = true) : Safe n D V [[(s, b)], g] T := by
  refine ⟨fun D' q => ?_, by have := h _ (carry_part _ g); simp only [List.foldl_cons, List.foldl_nil, carry_one]; rw [this.1, h1]⟩
  rcases q with q | q | q
  · rcases part_one q with rfl | rfl
    · exact ⟨.inl rfl, h0⟩
    · exact ⟨.inr h1, (h _ fun _ => .inl rfl).2⟩
  · rw [carry_one] at q; exact ⟨.inr (by rw [(h _ q).1, h1]), (h _ q).2⟩
  · rw [carry_one] at q; have q : D' = carry (set D s b) g := q; subst q; have := h _ (carry_part _ g); exact ⟨.inr (by rw [this.1, h1]), this.2⟩
theorem Safe.only {n D V s b T} (h0 : sound n D V = true) (h1 : tree (set D s b) = T) (h2 : sound n (set D s b) V = true) : Safe n D V [[(s, b)]] T := by
  refine ⟨fun D' q => ?_, h1⟩
  rcases q with q | q
  · rcases part_one q with rfl | rfl
    · exact ⟨.inl rfl, h0⟩
    · exact ⟨.inr h1, h2⟩
  · have q : D' = set D s b := q; subst q; exact ⟨.inr h1, h2⟩
section
variable {n : Nat} {D D' : Disk} {V : Vol} {d : Path} {t : Nat} {mine l : List Nat} {a : Name} {X Y : List (Nat × Nat)} {p : Nat × Nat}
/-- after writes that nobody sees: the numbers and sectors of the clusters in use, and the rows of the directory -/
theorem Here.idle_same (H : Here n D V d t mine l) {g : Writes} (h : ∀ w ∈ g, Idle D V l w) (P : Part D g D') :
    (∀ c ∈ l, Fat.after D' V c = Fat.after D V c) ∧ (∀ q ∈ places V mine, D' q.1 = D q.1) := by
  refine ⟨fun c m => ?_, fun q m => ?_⟩
  · rcases P (V.table + c / 128) with q | q
    · unfold Fat.after; rw [q]
    · exact (h _ q).table c m rfl
  · obtain ⟨⟨c, c1, c2, c3⟩, _⟩ := places_mem.1 m; exact idle_sector h P (H.mine_sub c1) c2 c3
theorem Here.idle_keep (H : Here n D V d t mine l) {g : Writes} (h : ∀ w ∈ g, Idle D V l w) (P : Part D g D') : ∀ c ∈ l, Keep D D' V c := fun c m => ⟨(H.idle_same h P).1 c m, fun _ a b => idle_sector h P m a b⟩
theorem Found.move (W : Found D V mine a X Y p) (h : ∀ q ∈ Files.places V mine, D' q.1 = D q.1) : Found D' V mine a X Y p := by
  have r : ∀ q ∈ Files.places V mine, row D' q = row D q := fun q m => by unfold row; rw [h q m]
  have rp := r p W.at_p
  refine ⟨W.places, ?_, by rw [rp]; exact W.live, by rw [rp]; exact W.listed, by rw [rp]; exact W.name⟩
  rw [List.map_congr_left fun q m => r q (by rw [W.places]; simp [m])]; exact W.before
theorem rows_move (h : ∀ q ∈ places V mine, D' q.1 = D q.1) : ends D' V mine = ends D V mine := ends_same fun q m => by unfold row; rw [h q m]
theorem Fore.move (pl : places V mine = X ++ p :: Y) (h : ∀ q ∈ places V mine, D' q.1 = D q.1) {ps} (f : Fore D X ps) : Fore D' X ps := fun s m => by
  obtain ⟨q, q1, q2, q3, q4⟩ := f s m; exact ⟨q, q1, q2, q3, by unfold row at q4 ⊢; rw [h q (by rw [pl]; simp [q1])]; exact q4⟩
/-- `without`, by the two parts -/
theorem without_eq (s : Slot) (ps : List Slot) (new : List UInt8) : without D s ps new = ([(s.sector, switched D (s.sector, s.at') (ps.filter (·.sector = s.sector)) new)], others D s.sector ps) := rfl
/-! ## It goes -/
/-- **An entry and its clusters go**, a file or an empty directory -/
theorem Here.remove (H : Here n D V d t mine l) {s : Slot} (W : Found D V mine a X Y (s.sector, s.at')) (ha : a ∉ dots) (U : those a ((ends D V mine).filter counts) = [row D (s.sector, s.at')]) {ps} (f : Fore D X ps)
    {fO kO lO} (o1 : [row D (s.sector, s.at')].mapM (own D V) = some fO) (o2 : Kin D V (subs [row D (s.sector, s.at')]) kO lO) {old : List Nat} (ho : ∀ c ∈ old, c ∈ fO.flatten ++ lO)
    (low : ∀ b r, Files.tree D (d ++ a :: b :: r) = none) : Safe n D V (Files.remove D V s ps old) (put (Files.tree D) (d ++ [a]) none) := by
  have ok1 := fun c m => (H.busy c m).1
  have I := unknown_idle H.fits ok1; have G := unknown_good H.fits
  obtain ⟨T1, l1, H1, m1⟩ := H.idle I G (carry_part D _)
  obtain ⟨S1, S2⟩ := H.idle_same I (carry_part D _)
  unfold Files.remove; rw [without_eq]; dsimp only
  refine .first (fun D' P => by obtain ⟨T, _, H', _⟩ := H.idle I G P; exact ⟨T, H'.sound⟩) ?_
  rw [← T1]; rw [← T1] at low
  have W1 := W.move S2; have f1 := f.move W.places S2
  have rp : row (carry D (unknown D V)) (s.sector, s.at') = row D (s.sector, s.at') := by unfold row; rw [S2 _ W.at_p]
  have sub : fO.flatten ++ lO ⊆ l := by
    have := H.in_place W ha (qs := []) (new := [0xE5]) (fun _ m => by simp at m) (fun _ m => by simp at m) (by simp) (gone_kind (by rw [H.row_len W.at_p]; omega)).1
    obtain ⟨_, P, Q, e, _⟩ := this; rw [List.filter_cons_of_pos (counts_of W.listed (W.name ▸ ha))] at e
    obtain ⟨_, _, _, o1', o2', _, s⟩ := H.parts e
    have := o1.symm.trans o1'; injection this with e; subst e; obtain ⟨rfl, rfl⟩ := o2.det o2'; exact s
  have K : ∀ c ∈ l, Keep D (carry D (unknown D V)) V c := H.idle_keep I (carry_part D _)
  have gk := gone_kind (e := row D (s.sector, s.at')) (by rw [H.row_len W.at_p]; omega)
  have nil : [patch (row (carry D (unknown D V)) (s.sector, s.at')) 0 [0xE5]].filter counts = [] := by rw [rp, List.filter_cons_of_neg (by simp [unlisted gk.2])]; rfl
  obtain ⟨⟨l2, H2, m2, L⟩, bf2, fo2, P, Q, u1, u2, e1, e2⟩ := H1.replace W1 ha (by rw [rows_move S2, rp]; exact U) (f1.sub (qs := ps.filter (·.sector = s.sector)) fun _ m => (List.mem_filter.1 m).1) (fun _ m => by simpa using (List.mem_filter.1 m).2)
    (new := [0xE5]) (by simp) (by rw [rp]; exact gk.1) (fO := fO) (kO := kO) (lO := lO) (fN := []) (kN := []) (lN := []) (by rw [rp]; exact files_same o1 fun c m => K c (sub (by simp [m])))
    (by rw [rp]; exact o2.same fun c m => K c (sub (by simp [m]))) (by rw [nil]; rfl) (by rw [nil]; exact .nil) (by simp) (by simp) (ns := [a]) (by simp) (by rw [nil]; simp)
  have sw : switched (carry D (unknown D V)) (s.sector, s.at') (ps.filter (·.sector = s.sector)) [0xE5] = switched D (s.sector, s.at') (ps.filter (·.sector = s.sector)) [0xE5] := by unfold switched; rw [S2 _ W.at_p]
  rw [sw] at H2 L e2 fo2 bf2; dsimp only at H2 L e2 fo2 bf2
  have S3 := (H1.sector W1.at_p (H.switched_len W (f.sub (qs := ps.filter (·.sector = s.sector)) fun _ m => (List.mem_filter.1 m).1) (new := [0xE5]) (by simp))).2.2.1
  refine .last H1.sound ?_ fun D' P' => ?_
  · refine put_tree L (by rw [H1.tree_dir, H2.tree_dir]) ?_ fun b r => ?_
    · rw [H2.tree_name ha (es := []) (by rw [e2, nil]; simp [those_append, u1, u2])]; simp
    · rw [low, H2.tree_name ha (es := []) (by rw [e2, nil]; simp [those_append, u1, u2])]; simp
  · have hl2 : ∀ c ∈ l2, c ∈ l ∧ c ∉ fO.flatten ++ lO := fun c m => by have := (m2 c).1 m; simp only [List.flatten_nil, List.append_nil, List.not_mem_nil, or_false] at this; exact ⟨(m1 c).1 this.1, this.2⟩
    have ok2 := fun c m => (H2.busy c m).1
    have z0 : D 0 = set (carry D (unknown D V)) s.sector (switched D (s.sector, s.at') (ps.filter (·.sector = s.sector)) [0xE5]) 0 := by
      unfold set; rw [if_neg (Nat.ne_of_lt (H.place W.at_p).1), carry_zero G]
    have ko : ∀ x ∈ old.map (·, 0), x.1 < V.top ∧ x.1 ∉ l2 := fun x m => by
      obtain ⟨c, c1, rfl⟩ := List.mem_map.1 m; exact ⟨(ok1 c (sub (ho c c1))).2, fun q => (hl2 c q).2 (ho c c1)⟩
    obtain ⟨T, _, H', _⟩ := H2.cleaned W.places bf2 (fo2 ps f1) (E := D) (g := table D V (old.map (·, 0)))
      (table_idle H2.fits ok2 z0 H.full (fun c m => ((S3 c (ok2 c m)).trans (S1 c (hl2 c m).1)).symm) ko) (table_good H2.fits H.full z0 fun x m => (ko x m).1)
      (fun k ne ⟨q, q1, q2⟩ => by unfold set; rw [if_neg ne, ← q2]; exact (S2 q (by rw [W.places]; simp [q1])).symm) P'
    exact ⟨T, H'.sound⟩
end
end Files
