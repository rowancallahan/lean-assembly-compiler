-- SPDX-License-Identifier: GPL-2.0-only
import Rows
/-! # A sound disk with one directory in view, and the step to the next disk: its tree, and again a sound disk. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
/-- a sound disk; the path `d` leads to the directory `t` with the clusters `mine`; `l`: all clusters in use -/
structure Here (n : Nat) (D : Disk) (V : Vol) (d : Path) (t : Nat) (mine l : List Nat) : Prop where
  full : Full D
  vol : vol (D 0) = some V
  sound : sound n D V = true
  top : V.top ≤ 65536
  kin : ∃ k, Kin D V [V.root] k l
  single : l.Nodup
  way : Way D V d V.root t
  run : Files.run D V 4096 t = some mine
  clean : ∀ a ∈ d, a ∉ dots
section
variable {n : Nat} {D D' : Disk} {V : Vol} {d : Path} {t : Nat} {mine l : List Nat}
theorem Here.fits (H : Here n D V d t mine l) : Fits n D V := .of H.full H.vol H.sound
theorem Way.mem : ∀ (d : Path) {c t k l}, Way D V d c t → Kin D V [c] k l → ∃ k' l', Kin D V [t] k' l' ∧ l'.Sublist l
  | [], _, _, _, _, h, K => by subst h; exact ⟨_, _, K, .refl _⟩
  | a :: d, c, t, k, l, ⟨es, e, w1, w2, w3, w4⟩, K => by
    cases K with
    | cons h1 h2 h3 h4 h5 =>
      cases h5; have := w1.symm.trans h2; injection this with same; subst same
      have me := (List.mem_filter.1 (show e ∈ those a _ by rw [w2]; simp)).1
      have m : cluster e ∈ subs (es.filter counts) := List.mem_map.2 ⟨e, List.mem_filter.2 ⟨me, by simpa using w3⟩, rfl⟩
      obtain ⟨A, B, ab⟩ := List.append_of_mem m
      rw [ab, show A ++ cluster e :: B = A ++ ([cluster e] ++ B) by simp] at h4
      obtain ⟨_, _, _, _, _, z2, rfl, rfl⟩ := Kin.split _ h4
      obtain ⟨_, _, _, _, u1, _, rfl, rfl⟩ := Kin.split _ z2
      obtain ⟨k', l', g, s⟩ := Way.mem d w4 u1
      refine ⟨k', l', g, s.trans ?_⟩
      rw [List.append_nil]; exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)
/-- the directory in view, by its structure -/
theorem Here.at (H : Here n D V d t mine l) : ∃ k' l' files kk lk, Kin D V [t] k' l' ∧ l'.Sublist l ∧ ((ends D V mine).filter counts).mapM (own D V) = some files ∧ Kin D V (subs ((ends D V mine).filter counts)) kk lk ∧ l' = mine ++ files.flatten ++ lk := by
  obtain ⟨k, K⟩ := H.kin; obtain ⟨k', l', g, s⟩ := H.way.mem d K
  refine ⟨k', l', ?_⟩
  cases g with
  | cons h1 h2 h3 h4 h5 =>
    cases h5; have := h1.symm.trans H.run; injection this with e; subst e
    have := h2.symm.trans (all_rows _ _ _ h1); injection this with e; subst e
    exact ⟨_, _, _, .cons h1 h2 h3 h4 .nil, s, h3, h4, by simp⟩
theorem Here.mine_sub (H : Here n D V d t mine l) : mine ⊆ l := by
  obtain ⟨_, _, _, _, _, _, s, _, _, rfl⟩ := H.at; exact fun a m => s.subset (by simp [m])
theorem Here.mine_single (H : Here n D V d t mine l) : mine.Nodup := by
  obtain ⟨_, _, _, _, _, _, s, _, _, rfl⟩ := H.at
  exact (H.single.sublist s).sublist ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
theorem Here.busy (H : Here n D V d t mine l) : ∀ c ∈ l, ok V c ∧ Fat.after D V c ≠ 0 := by obtain ⟨_, K⟩ := H.kin; exact K.busy
/-- the tree, from the root -/
theorem Here.tree (H : Here n D V d t mine l) (p : Path) : tree D p = if ∃ a ∈ p, a ∈ dots then none else look D V p V.root := by
  obtain ⟨_, K⟩ := H.kin; exact tree_look H.vol H.top K H.single p
/-- the tree in the directory in view -/
theorem Here.tree_in (H : Here n D V d t mine l) (q : Path) : Files.tree D (d ++ q) = if ∃ a ∈ q, a ∈ dots then none else look D V q t := by
  rw [H.tree, H.way.look]; congr 1; simp only [List.mem_append, eq_iff_iff]
  exact ⟨fun ⟨a, m, h⟩ => ⟨a, m.resolve_left fun m => H.clean a m h, h⟩, fun ⟨a, m, h⟩ => ⟨a, .inr m, h⟩⟩
/-- **One directory changes.** `come` are new clusters, free before, or some of those that went -/
theorem Here.turn (H : Here n D V d t mine l) {P old new Q mine' fO fN kO lO kN lN} (T : Turn D D' V t P old new Q mine mine' fO fN kO lO kN lN) (f' : Full D') (z : D' 0 = D 0)
    (q : ∀ a ∈ l, a ∉ mine ++ fO.flatten ++ lO → Keep D D' V a) (s : (mine' ++ fN.flatten ++ lN).Nodup) (c : ∀ a ∈ mine' ++ fN.flatten ++ lN, a ∈ mine ++ fO.flatten ++ lO ∨ a ∉ l) :
    ∃ l', Here n D' V d t mine' l' ∧ (∀ a, a ∈ l' ↔ (a ∈ l ∧ a ∉ mine ++ fO.flatten ++ lO) ∨ a ∈ mine' ++ fN.flatten ++ lN) ∧ (∀ a ∈ mine ++ fO.flatten ++ lO, a ∈ l) ∧
      ∀ p, (¬ d <+: p ∨ ∃ a r, p = d ++ a :: r ∧ (∀ e ∈ old, e.take 11 ≠ a) ∧ ∀ e ∈ new, e.take 11 ≠ a) → Files.tree D' p = Files.tree D p := by
  obtain ⟨k, K⟩ := H.kin
  obtain ⟨⟨k', l', R, i1, i2, i3⟩, W, L⟩ := T.kin_all d H.way K H.single q
  have cnt := List.nodup_iff_count.1 H.single; have cs := List.nodup_iff_count.1 s
  have sl : l'.Nodup := List.nodup_iff_count.2 fun a => by
    have a1 := i2.count_eq a; have a2 := i3.count_eq a; have a3 := cnt a; have a4 := cs a
    rw [List.count_append] at a1 a2
    by_cases m : a ∈ mine' ++ fN.flatten ++ lN
    · rcases c a m with g | g
      · have := List.count_pos_iff.2 g; omega
      · have := List.count_eq_zero.2 g; omega
    · have := List.count_eq_zero.2 m; omega
  have H' : Here n D' V d t mine' l' := ⟨f', z ▸ H.vol, kin_sound H.sound z i1 sl, H.top, ⟨_, i1⟩, sl, W, T.run', H.clean⟩
  refine ⟨l', H', fun a => ?_, fun a m => i2.mem_iff.2 (List.mem_append_right _ m), fun p h => ?_⟩
  · rw [i3.mem_iff, i2.mem_iff]
    constructor
    · intro m; rcases List.mem_append.1 m with m | m
      · refine .inl ⟨List.mem_append_left _ m, fun g => ?_⟩
        have a1 := i2.count_eq a; have a3 := cnt a; rw [List.count_append] at a1
        have := List.count_pos_iff.2 m; have := List.count_pos_iff.2 g; omega
      · exact .inr m
    · rintro (⟨m, g⟩ | m)
      · exact (List.mem_append.1 m).elim (List.mem_append_left _) fun m => absurd m g
      · exact List.mem_append_right _ m
  · rw [H.tree, H'.tree]; rcases h with h | ⟨a, r, rfl, h1, h2⟩
    · rw [L p h]
    · rw [H.way.look, H'.way.look]
      obtain ⟨_, _, g, s⟩ := H.way.mem d K
      rw [T.look_other g (H.single.sublist s) (fun a m n => q a (s.subset m) n) h1 h2]
/-- **Nothing that counts changes**: the clusters keep their numbers and, but for the directory in view, their sectors; and in this directory the same entries count -/
theorem Here.still (H : Here n D V d t mine l) (f' : Full D') (z : D' 0 = D 0) (a : ∀ c ∈ l, Fat.after D' V c = Fat.after D V c) (q : ∀ c ∈ l, c ∉ mine → Keep D D' V c)
    (e : (ends D' V mine).filter counts = (ends D V mine).filter counts) : Files.tree D' = Files.tree D ∧ ∃ l', Here n D' V d t mine l' ∧ ∀ a, a ∈ l' ↔ a ∈ l := by
  have r' : Files.run D' V 4096 t = some mine := run_same _ _ _ H.run fun c m => a c (H.mine_sub m)
  have T : Turn D D' V t ((ends D V mine).filter counts) [] [] [] mine mine [] [] [] [] [] [] :=
    ⟨H.run, ⟨_, all_rows _ _ _ H.run, by simp⟩, rfl, .nil, r', ⟨_, all_rows _ _ _ r', by simp [e]⟩, rfl, .nil⟩
  obtain ⟨l', H', m, m', L⟩ := H.turn T f' z (fun c m n => q c m (by simpa using n)) (by simpa using H.mine_single) (fun a m => .inl m)
  refine ⟨funext fun p => ?_, l', H', fun a => by rw [m a]; simp only [List.flatten_nil, List.append_nil]; exact ⟨fun h => h.elim (·.1) (H.mine_sub ·), fun h => (Classical.em (a ∈ mine)).elim .inr fun g => .inl ⟨h, g⟩⟩⟩
  by_cases h : d <+: p
  · obtain ⟨r, rfl⟩ := h; cases r with
    | nil => rw [H.tree_in, H'.tree_in]; simp [look]
    | cons a r => exact L _ (.inr ⟨a, r, rfl, by simp, by simp⟩)
  · exact L p (.inl h)
end
/-! ## What `seek` found -/
theorem fine_dots {a : Name} (h : fineB a = true) : a ∉ dots := by
  intro m; simp only [dots, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> revert h <;> decide +kernel
theorem go_way {D V} : ∀ (p : Path) {c t}, (∀ a ∈ p, a ∉ dots) → go D V p c = .ok t → Way D V p c t
  | [], _, _, _, h => by simp only [go, Except.ok.injEq] at h; exact h
  | a :: p, c, t, k, h => by
    rw [go] at h; split at h
    · cases h
    · rename_i es h1; have e := those_listed (k a (by simp)) es
      simp only [e] at h; split at h
      · cases h
      · rename_i e he; split at h
        · rename_i g; exact ⟨es, e, h1, he, g, go_way p (fun a m => k a (by simp [m])) h⟩
        · cases h
      · cases h
/-- the entry `e` with the name `a` stands at the place `p`, behind the rows `X`; there is no other one with this name -/
structure Found (D : Disk) (V : Vol) (mine : List Nat) (a : Name) (X Y : List (Nat × Nat)) (p : Nat × Nat) : Prop where
  places : places V mine = X ++ p :: Y
  before : (X.map (row D)).all live = true
  live : Files.live (row D p) = true
  listed : Dir.listed (row D p) = true
  name : (row D p).take 11 = a
theorem named_those {D V mine a} : (named D V mine a).map (·.1.e) = (ends D V mine).filter fun e => decide (Dir.listed e ∧ e.take 11 = a) := by
  have h1 : ends D V mine = ((slots D V mine).takeWhile (·.e.getD 0 0 != 0)).map (·.e) := by
    unfold ends; rw [slots_places, List.takeWhile_map, List.takeWhile_map, List.map_map]; rfl
  have h2 : ∀ L : List Slot, (L.zipIdx.filter fun (s, _) => decide (Dir.listed s.e ∧ s.e.take 11 = a)).map (·.1) = L.filter fun s => decide (Dir.listed s.e ∧ s.e.take 11 = a) := fun L => by
    conv => rhs; rw [← List.zipIdx_map_fst 0 L, List.filter_map]
    rfl
  rw [h1, List.filter_map]; unfold named; rw [show (fun x : Slot × Nat => x.1.e) = (fun s : Slot => s.e) ∘ Prod.fst from rfl, ← List.map_map, h2]; rfl
theorem named_found {D V mine a s i} (h : (s, i) ∈ named D V mine a) : ∃ X Y, Found D V mine a X Y (s.sector, s.at') ∧ X.length = i ∧ s.e = row D (s.sector, s.at') := by
  unfold named at h; rw [List.mem_filter] at h; obtain ⟨m, h2⟩ := h; simp only [decide_eq_true_eq] at h2
  rw [slots_places, List.takeWhile_map] at m
  generalize hL : (places V mine).takeWhile ((fun x : Slot => x.e.getD 0 0 != 0) ∘ fun q => (⟨q.1, q.2, row D q⟩ : Slot)) = L at m
  have m := List.mem_zipIdx m; simp only [Nat.zero_add, Nat.sub_zero] at m; obtain ⟨-, m1, m2⟩ := m
  simp only [List.length_map] at m1; rw [List.getElem_map] at m2
  have pre : L <+: places V mine := hL ▸ List.takeWhile_prefix _
  have al : ∀ q ∈ L, live (row D q) = true := fun q m => by
    rw [← hL] at m; exact List.all_eq_true.1 List.all_takeWhile q m
  obtain ⟨Z, hZ⟩ := pre
  have cut : L = L.take i ++ L[i] :: L.drop (i + 1) := by rw [List.getElem_cons_drop]; simp
  have hs : (s.sector, s.at') = L[i] := by rw [m2]
  refine ⟨L.take i, L.drop (i + 1) ++ Z, ⟨?_, ?_, ?_, ?_, ?_⟩, by simp; omega, by rw [m2]⟩
  · rw [hs, ← hZ]; exact (congrArg (· ++ Z) cut).trans (List.append_assoc _ _ _)
  · simp only [List.all_map, List.all_eq_true]; exact fun q m => al q (List.mem_of_mem_take m)
  · rw [hs]; exact al _ (List.getElem_mem _)
  · have := h2.1; rw [m2] at this; rw [hs]; exact this
  · have := h2.2; rw [m2] at this; rw [hs]; exact this
end Files
