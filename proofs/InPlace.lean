-- SPDX-License-Identifier: GPL-2.0-only
import Marks
/-! # An entry that is there gets other bytes, and the pieces of its long name go: in one sector, and later in the other ones. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
section
variable {n : Nat} {D D' : Disk} {V : Vol} {d : Path} {t : Nat} {mine l : List Nat} {a : Name} {X Y : List (Nat × Nat)} {p : Nat × Nat}
/-- slots of rows in front of the entry, no files -/
def Fore (D : Disk) (X : List (Nat × Nat)) (ps : List Slot) : Prop := ∀ s ∈ ps, ∃ q ∈ X, s.sector = q.1 ∧ s.at' = q.2 ∧ counts (row D q) = false
theorem Fore.sub {ps qs : List Slot} (h : Fore D X ps) (s : qs ⊆ ps) : Fore D X qs := fun x m => h x (s m)
theorem Found.at_p (W : Found D V mine a X Y p) : p ∈ Files.places V mine := by rw [W.places]; simp
theorem Found.fore (W : Found D V mine a X Y p) {ps} (h : Fore D X ps) : ∀ s ∈ ps, s.at' < 16 := fun s m => by
  obtain ⟨q, q1, _, q3, _⟩ := h s m; rw [q3]; exact (places_mem.1 (by rw [W.places]; simp [q1] : q ∈ Files.places V mine)).2
/-- the sector with the entry: `new` at its beginning, pieces gone -/
def switched (D : Disk) (p : Nat × Nat) (qs : List Slot) (new : List UInt8) : List UInt8 := kills qs (patch (D p.1) (32 * p.2) new)
theorem Here.row_len (H : Here n D V d t mine l) {q} (m : q ∈ places V mine) : (row D q).length = 32 := ent_len (H.full _) (places_mem.1 m).2
theorem Here.switched_len (H : Here n D V d t mine l) (W : Found D V mine a X Y p) {qs new} (h : Fore D X qs) (z : new.length ≤ 32) : (switched D p qs new).length = 512 := by
  have := (places_mem.1 W.at_p).2
  exact kills_len _ _ (by rw [patch_len (by rw [H.full]; omega)]; exact H.full _) (W.fore h)
theorem Here.in_place (H : Here n D V d t mine l) (W : Found D V mine a X Y p) (ha : a ∉ dots) {qs new} (h : Fore D X qs) (hs : ∀ s ∈ qs, s.sector = p.1) (z : new.length ≤ 32) (lv : live (patch (row D p) 0 new) = true) :
    (∀ q ∈ places V mine, q ≠ p → Mild (row D q) (row (set D p.1 (switched D p qs new)) q)) ∧
    ∃ P Q, (ends D V mine).filter counts = P ++ [row D p].filter counts ++ Q ∧ (ends (set D p.1 (switched D p qs new)) V mine).filter counts = P ++ [patch (row D p) 0 new].filter counts ++ Q := by
  have p16 := (places_mem.1 W.at_p).2
  have b512 : (patch (D p.1) (32 * p.2) new).length = 512 := by rw [patch_len (by rw [H.full]; omega)]; exact H.full _
  have sg := places_single H.fits mine H.mine_single fun c m => (H.busy c (H.mine_sub m)).1
  have X1 : ∀ q ∈ X, live (row D q) = true := by simpa using W.before
  -- a killed row is one of `X`
  have kx : ∀ j, (∃ s ∈ qs, s.at' = j) → (p.1, j) ∈ X ∧ counts (row D (p.1, j)) = false := fun j ⟨s, s1, s2⟩ => by
    obtain ⟨q, q1, q2, q3, q4⟩ := h s s1; have : q = (p.1, j) := by rw [← hs s s1, ← s2, q2, q3]
    subst this; exact ⟨q1, q4⟩
  have rp : row (set D p.1 (switched D p qs new)) p = patch (row D p) 0 new := by
    rw [row_set, if_pos rfl]; unfold switched
    rcases kills_ent qs _ b512 (W.fore h) p.2 with e | ⟨k, _⟩
    · rw [e, ent_patch0 (H.full _) p16 z, if_pos rfl]; rfl
    · exact absurd (kx _ k).2 (by rw [counts_of W.listed (W.name ▸ ha)]; simp)
  have rq : ∀ q ∈ places V mine, q ≠ p → Mild (row D q) (row (set D p.1 (switched D p qs new)) q) := fun q m ne => by
    rw [row_set]; split
    · rename_i e; have ne2 : q.2 ≠ p.2 := fun g => ne (Prod.ext e g)
      have same : ent (patch (D p.1) (32 * p.2) new) q.2 = row D q := by rw [ent_patch0 (H.full _) p16 z, if_neg ne2, ← e]; rfl
      unfold switched; rcases kills_ent qs _ b512 (W.fore h) q.2 with g | ⟨k, g⟩
      · rw [g, same]; exact .inl rfl
      · have k := kx _ k; rw [show (p.1, q.2) = q from Prod.ext e.symm rfl] at k; rw [g, same]
        have G := gone_kind (e := row D q) (by rw [H.row_len m]; omega)
        exact .inr ⟨X1 q k.1, G.1, k.2, unlisted G.2⟩
    · exact .inl rfl
  refine ⟨rq, ?_⟩
  have pn : ∀ q ∈ X ++ Y, q ≠ p := fun q m e => by
    subst e; rw [W.places, List.nodup_append, List.nodup_cons] at sg
    rcases List.mem_append.1 m with m | m
    · exact sg.2.2 q m q (by simp) rfl
    · exact sg.2.1.1 m
  have := rows_change (row D) (row (set D p.1 (switched D p qs new))) (X := X) (Y := Y) (p := p) W.before (fun q m => rq q (by rw [W.places]; simp at m ⊢; grind) (pn q m)) W.live (by rw [rp]; exact lv)
  unfold ends; rw [W.places]; rw [rp] at this; exact this
theorem Here.parts (H : Here n D V d t mine l) {P old Q} (e : (ends D V mine).filter counts = P ++ old ++ Q) : ∃ fO kO lO, old.mapM (own D V) = some fO ∧ Kin D V (subs old) kO lO ∧ (fO.flatten ++ lO).Nodup ∧ fO.flatten ++ lO ⊆ l ∧ ∀ c ∈ fO.flatten ++ lO, c ∉ mine := by
  obtain ⟨_, _, files, kk, lk, _, s, g1, g2, rfl⟩ := H.at
  rw [e] at g1 g2; rw [subs_append, subs_append] at g2
  obtain ⟨x, fQ, x1, x2, rfl⟩ := (mapM_append _ _ _ _).1 g1
  obtain ⟨fP, y, y1, y2, rfl⟩ := (mapM_append _ _ _ _).1 x1
  obtain ⟨_, _, _, _, z1, _, rfl, rfl⟩ := Kin.split _ g2
  obtain ⟨_, _, _, _, _, u2, rfl, rfl⟩ := Kin.split _ z1
  refine ⟨y, _, _, y2, u2, List.nodup_iff_count.2 fun a => ?_, fun a m => s.subset (by simp only [List.flatten_append, List.mem_append] at m ⊢; grind), fun a m q => ?_⟩
  all_goals have cnt := List.nodup_iff_count.1 (H.single.sublist s) a
  · simp only [List.count_append, List.flatten_append] at cnt ⊢; omega
  · have := List.count_pos_iff.2 m; have := List.count_pos_iff.2 q; simp only [List.count_append, List.flatten_append] at *; omega
/-- the clusters of a file: in use, each once, not those of the directory -/
theorem Here.old (H : Here n D V d t mine l) (W : Found D V mine a X Y p) (ha : a ∉ dots) {old} (ho : own D V (row D p) = some old) : old.Nodup ∧ old ⊆ l ∧ ∀ c ∈ old, c ∉ mine := by
  obtain ⟨_, P, Q, e, _⟩ := H.in_place W ha (qs := []) (new := [0xE5]) (fun _ m => by simp at m) (fun _ m => by simp at m) (by simp) (gone_kind (by rw [H.row_len W.at_p]; omega)).1
  rw [List.filter_cons_of_pos (counts_of W.listed (W.name ▸ ha))] at e; change _ = P ++ [row D p] ++ Q at e
  obtain ⟨fO, _, _, o1, _, s, s', s2⟩ := H.parts e
  have : fO = [old] := by simp [ho] at o1; exact o1.symm
  subst this
  exact ⟨by simpa using (List.nodup_append.1 s).1, fun c m => s' (by simp [m]), fun c m => s2 c (by simp [m])⟩
theorem alone {P Q : List (List UInt8)} {e : List UInt8} (h : those a (P ++ [e] ++ Q) = [e]) (n : e.take 11 = a) : those a P = [] ∧ those a Q = [] := by
  rw [those_append, those_append, show those a [e] = [e] by simp [those, n]] at h
  have := congrArg List.length h; simp only [List.length_append, List.length_singleton] at this
  exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
/-- what is found is alone, if `named` gives only it -/
theorem named_alone {s : Slot} {i : Nat} (ha : a ∉ dots) (h : named D V mine a = [(s, i)]) : those a ((ends D V mine).filter counts) = [s.e] := by
  rw [← those_listed ha, ← named_those, h]; rfl
theorem named_free (ha : a ∉ dots) (h : named D V mine a = []) : those a ((ends D V mine).filter counts) = [] := by
  rw [← those_listed ha, ← named_those, h]; rfl
/-- **The entry with the name `a` gets new bytes**: the step, and the entries with it before and after -/
theorem Here.replace (H : Here n D V d t mine l) (W : Found D V mine a X Y p) (ha : a ∉ dots) (U : those a ((ends D V mine).filter counts) = [row D p])
    {qs new} (h : Fore D X qs) (hs : ∀ s ∈ qs, s.sector = p.1) (z : new.length ≤ 32) (lv : live (patch (row D p) 0 new) = true) {fN kN lN fO kO lO}
    (o1 : [row D p].mapM (own D V) = some fO) (o2 : Kin D V (subs [row D p]) kO lO)
    (n1 : ([patch (row D p) 0 new].filter counts).mapM (own D V) = some fN) (n2 : Kin D V (subs ([patch (row D p) 0 new].filter counts)) kN lN)
    (s : (fN.flatten ++ lN).Nodup) (c : ∀ a ∈ fN.flatten ++ lN, a ∈ fO.flatten ++ lO ∨ a ∉ l) {ns : List Name} (h1 : a ∈ ns) (h2 : ∀ e ∈ [patch (row D p) 0 new].filter counts, e.take 11 ∈ ns) :
    Stepped n D (set D p.1 (switched D p qs new)) V d t mine l (fO.flatten ++ lO) (fN.flatten ++ lN) ns ∧
    (X.map (row (set D p.1 (switched D p qs new)))).all live = true ∧ (∀ ps, Fore D X ps → Fore (set D p.1 (switched D p qs new)) X ps) ∧
    ∃ P Q, those a P = [] ∧ those a Q = [] ∧ (ends D V mine).filter counts = P ++ [row D p] ++ Q ∧ (ends (set D p.1 (switched D p qs new)) V mine).filter counts = P ++ [patch (row D p) 0 new].filter counts ++ Q := by
  obtain ⟨mi, P, Q, e, e'⟩ := H.in_place W ha h hs z lv
  have cp : [row D p].filter counts = [row D p] := by rw [List.filter_cons_of_pos (counts_of W.listed (W.name ▸ ha))]; rfl
  rw [cp] at e
  refine ⟨H.switch W.at_p (H.switched_len W h z) e e' o1 o2 n1 n2 s c (by simpa [W.name] using h1) h2, ?_⟩
  have mx : ∀ q ∈ X, Mild (row D q) (row (set D p.1 (switched D p qs new)) q) := fun q m => mi q (by rw [W.places]; simp [m]) fun g => by
    have sg := places_single H.fits mine H.mine_single fun c m => (H.busy c (H.mine_sub m)).1
    subst g; rw [W.places, List.nodup_append] at sg; exact sg.2.2 q m q (by simp) rfl
  refine ⟨mild_live _ _ X mx W.before, fun ps f s m => ?_, P, Q, ?_⟩
  · obtain ⟨q, q1, q2, q3, q4⟩ := f s m; exact ⟨q, q1, q2, q3, (mx q q1).elim (fun e => e ▸ q4) (·.2.2.2)⟩
  rw [e] at U; obtain ⟨u1, u2⟩ := alone U W.name; exact ⟨u1, u2, e, e'⟩
/-! ## The pieces in other sectors -/
/-- the sectors of these slots, without them -/
def others (D : Disk) (s : Nat) (ps : List Slot) : Writes := ((ps.map (·.sector)).eraseDups.filter (· ≠ s)).map fun k => (k, kills (ps.filter (·.sector = k)) (D k))
theorem fore_lt (pl : places V mine = X ++ p :: Y) {ps} (h : Fore D X ps) : ∀ s ∈ ps, s.at' < 16 := fun s m => by
  obtain ⟨q, q1, _, q3, _⟩ := h s m; rw [q3]; exact (places_mem.1 (by rw [pl]; simp [q1] : q ∈ places V mine)).2
/-- any part of these writes, and of idle ones: nothing that counts changes -/
theorem Here.cleaned (H : Here n D V d t mine l) (pl : places V mine = X ++ p :: Y) (bf : (X.map (row D)).all live = true) {ps} (h : Fore D X ps) {g : Writes} (hg : ∀ w ∈ g, Idle D V l w) (Gg : Good n g) {E : Disk} (hE : ∀ k, k ≠ p.1 → (∃ q ∈ X, q.1 = k) → E k = D k) (P : Part D (g ++ others E p.1 ps) D') :
    Files.tree D' = Files.tree D ∧ ∃ l', Here n D' V d t mine l' ∧ ∀ a, a ∈ l' ↔ a ∈ l := by
  have X1 : ∀ q ∈ X, live (row D q) = true := by simpa using bf
  have inp : ∀ q ∈ X, q ∈ places V mine := fun q m => by rw [pl]; simp [m]
  have ot : ∀ w ∈ others E p.1 ps, (∃ q ∈ X, w.1 = q.1) ∧ w.2 = kills (ps.filter (·.sector = w.1)) (D w.1) := fun w m => by
    unfold others at m; simp only [List.mem_map, List.mem_filter, List.mem_eraseDups, decide_eq_true_eq] at m
    obtain ⟨k, ⟨⟨s, s1, rfl⟩, k2⟩, rfl⟩ := m; obtain ⟨q, q1, q2, _⟩ := h s s1
    exact ⟨⟨q, q1, q2⟩, by dsimp only; rw [hE _ (by simpa using k2) ⟨q, q1, q2.symm⟩]⟩
  refine H.part (g := g ++ others E p.1 ps) (fun w m => ?_) P ?_
  · rcases List.mem_append.1 m with m | m
    · exact (hg w m).near (Gg w m).2.2
    · obtain ⟨⟨q, q1, q2⟩, e⟩ := ot w m; obtain ⟨a1, _, _, a4, a5⟩ := H.place (inp q q1); rw [← q2] at a1 a4 a5
      refine ⟨by omega, ?_, fun c m e => absurd e (a4 c (H.busy c m).1), fun c m => a5 c (H.busy c m).1⟩
      rw [e]; exact kills_len _ _ (H.full _) (fore_lt pl (h.sub (fun _ m => (List.mem_filter.1 m).1)))
  · refine mild_while (row D) (row D') _ fun q m => ?_
    rcases P q.1 with e | e
    · unfold row; rw [e]; exact .inl rfl
    · rcases List.mem_append.1 e with e | e
      · obtain ⟨⟨c, c1, c2, c3⟩, _⟩ := places_mem.1 m; exact absurd ⟨c2, c3⟩ ((hg _ e).data c (H.mine_sub c1))
      · have e := (ot _ e).2; dsimp only at e
        rcases kills_ent (ps.filter (·.sector = q.1)) (D q.1) (H.full _) (fore_lt pl (h.sub (fun _ m => (List.mem_filter.1 m).1))) q.2 with k | ⟨⟨s, s1, s2⟩, k⟩
        · unfold row; rw [e, k]; exact .inl rfl
        · have s1 := List.mem_filter.1 s1; obtain ⟨q', q1, q2, q3, q4⟩ := h s s1.1
          have : q' = q := Prod.ext (by rw [← q2]; simpa using s1.2) (by rw [← q3, s2]); subst this
          have G := gone_kind (e := row D q') (by rw [H.row_len m]; omega)
          refine .inr ⟨X1 _ q1, ?_, q4, unlisted ?_⟩
          · unfold row at G ⊢; rw [e, k]; exact G.1
          · unfold row at G ⊢; rw [e, k]; exact G.2
end
end Files
