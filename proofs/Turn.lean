-- SPDX-License-Identifier: GPL-2.0-only
import TreeKin
/-! # One directory changes, and nothing else: what becomes of the tree and of the clusters in use. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
/-- the number of this cluster in the table and its sectors are the same on both disks -/
def Keep (D D' : Disk) (V : Vol) (c : Nat) : Prop := Fat.after D' V c = Fat.after D V c ∧ ∀ s, first V c ≤ s → s < first V c + V.per → D' s = D s
section
variable {D D' : Disk} {V : Vol}
theorem Keep.entries {c : Nat} (h : Keep D D' V c) : Dir.clusterEntries D' V c = Dir.clusterEntries D V c := flatMap_same _ _ _ fun s m => by
  simp only [List.mem_range'_1] at m; rw [h.2 s m.1 m.2]
theorem Keep.bytes {c : Nat} (h : Keep D D' V c) : Fat.bytes D' V c = Fat.bytes D V c := flatMap_same _ _ _ fun s m => by
  simp only [List.mem_range'_1] at m; rw [h.2 s m.1 m.2]
theorem all_same (k : Nat) : ∀ c r, run D V k c = some r → (∀ a ∈ r, Keep D D' V a) → Dir.all D' V k c = Dir.all D V k c := by
  induction k with
  | zero => intro c r h; unfold run at h; cases h
  | succ k ih =>
    intro c r h q; unfold run at h; rw [all_succ, all_succ]; split at h
    · rename_i o; split at h
      · rename_i z; injection h with h; subst h; have m := q c (by simp); rw [m.entries, m.1, if_pos o, if_pos o, if_pos (.inr z), if_pos (.inr z)]
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨t, h1, rfl⟩ := h
        have m := q c (by simp); rw [m.entries, m.1, ih _ _ h1 fun x k => q x (by simp [k])]
    · cases h
theorem files_same {es : List (List UInt8)} {fs : List (List Nat)} (h : es.mapM (own D V) = some fs) (q : ∀ a ∈ fs.flatten, Keep D D' V a) : es.mapM (own D' V) = some fs :=
  mapM_same _ _ _ _ h fun _ _ f fm o => own_same o fun a m => (q a (List.mem_flatten.2 ⟨f, fm, m⟩)).1
theorem Kin.same {ds k l} (h : Kin D V ds k l) : (∀ a ∈ l, Keep D D' V a) → Kin D' V ds k l := by
  induction h with
  | nil => intro _; exact .nil
  | cons h1 h2 h3 _ _ i4 i5 =>
    intro q; simp only [List.mem_append] at q
    exact .cons (run_same _ _ _ h1 fun a m => (q a (.inl (.inl (.inl m)))).1) ((all_same _ _ _ h1 fun a m => q a (.inl (.inl (.inl m)))).trans h2)
      (files_same h3 fun a m => q a (.inl (.inl (.inr m)))) (i4 fun a m => q a (.inl (.inr m))) (i5 fun a m => q a (.inr m))
theorem body_same {e f} (h : own D V e = some f) (q : ∀ a ∈ f, Keep D D' V a) : body D' V e = body D V e := by
  unfold body; rw [h, own_same h fun a m => (q a m).1]; simp only [Option.getD_some]; rw [flatMap_same _ _ _ fun a m => (q a m).bytes]
theorem Kin.sub {ds k l} (h : Kin D V ds k l) {c} (m : c ∈ ds) : ∃ k' l', Kin D V [c] k' l' ∧ l' ⊆ l := by
  have : c ∈ k := by
    induction h with
    | nil => simp at m
    | cons _ _ _ _ _ _ i5 =>
      rcases List.mem_cons.1 m with rfl | m
      · simp
      · simp [i5 m]
  obtain ⟨k', l', a, b, _⟩ := h.mem c this; exact ⟨k', l', a, b.subset⟩
/-- same clusters, same content -/
theorem look_same : ∀ (p : Path) {c k l}, Kin D V [c] k l → (∀ a ∈ l, Keep D D' V a) → look D' V p c = look D V p c
  | [], _, _, _, _, _ => rfl
  | a :: t, c, _, _, h, q => by
    cases h with
    | cons h1 h2 h3 h4 h5 =>
      simp only [List.mem_append] at q
      rw [look_cons h2, look_cons ((all_same _ _ _ h1 fun a m => q a (.inl (.inl (.inl m)))).trans h2)]
      split
      · rename_i e he
        have me := (List.mem_filter.1 (show e ∈ those a _ by rw [he]; simp)).1
        by_cases d : isDir e
        · rw [if_pos d, if_pos d]
          obtain ⟨k', l', g, g'⟩ := h4.sub (c := cluster e) (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨me, by simpa using d⟩, rfl⟩)
          exact look_same t g fun a m => q a (.inl (.inr (g' m)))
        · rw [if_neg d, if_neg d]
          obtain ⟨f, f1, f2⟩ := mapM_mem _ _ _ h3 e me
          rw [body_same f2 fun a m => q a (.inl (.inl (.inr (List.mem_flatten.2 ⟨f, f1, m⟩))))]
      · rfl
/-- the path `d` leads from the directory `c` to the directory `t`, and each name on it stands once -/
def Way (D : Disk) (V : Vol) : Path → Nat → Nat → Prop
  | [], c, t => c = t
  | a :: d, c, t => ∃ es e, Dir.all D V 4096 c = some es ∧ those a (es.filter counts) = [e] ∧ isDir e ∧ Way D V d (cluster e) t
theorem Way.look : ∀ (d : Path) {c t}, Way D V d c t → ∀ q, look D V (d ++ q) c = Files.look D V q t
  | [], _, _, h, q => by subst h; rfl
  | a :: d, _, _, ⟨_, _, h1, h2, h3, h4⟩, q => by rw [List.cons_append, look_cons h1, h2]; simp only [if_pos h3]; exact Way.look d h4 q
/-- **The directory `t` before and after.** Of its entries that count, `old` become `new`; `P` and `Q` stay. `mine`: its own clusters, `fO` those of the files in `old`, `lO` those of the directories in `old` and below. -/
structure Turn (D D' : Disk) (V : Vol) (t : Nat) (P old new Q : List (List UInt8)) (mine mine' : List Nat) (fO fN : List (List Nat)) (kO lO kN lN : List Nat) : Prop where
  run : run D V 4096 t = some mine
  all : ∃ es, Dir.all D V 4096 t = some es ∧ es.filter counts = P ++ old ++ Q
  files : old.mapM (own D V) = some fO
  kin : Kin D V (subs old) kO lO
  run' : Files.run D' V 4096 t = some mine'
  all' : ∃ es, Dir.all D' V 4096 t = some es ∧ es.filter counts = P ++ new ++ Q
  files' : new.mapM (own D' V) = some fN
  kin' : Kin D' V (subs new) kN lN
theorem mapM_append {A B : Type} (f : A → Option B) : ∀ (a b : List A) (r : List B), (a ++ b).mapM f = some r ↔ ∃ x y, a.mapM f = some x ∧ b.mapM f = some y ∧ r = x ++ y := by
  intro a; induction a with
  | nil => intro b r; simp [eq_comm]
  | cons h t ih =>
    intro b r; simp only [List.cons_append, List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, ih]
    constructor
    · rintro ⟨z, z1, _, ⟨x, y, x1, y1, rfl⟩, rfl⟩; exact ⟨z :: x, y, ⟨z, z1, x, x1, rfl⟩, y1, rfl⟩
    · rintro ⟨_, y, ⟨z, z1, x, x1, rfl⟩, y1, rfl⟩; exact ⟨z, z1, _, ⟨x, y, x1, y1, rfl⟩, rfl⟩
theorem single_append {a b : List Nat} (h : (a ++ b).Nodup) {x : Nat} (m : x ∈ a) : x ∉ b := fun n => (List.nodup_append.1 h).2.2 x m x n rfl
variable {t : Nat} {P old new Q : List (List UInt8)} {mine mine' : List Nat} {fO fN : List (List Nat)} {kO lO kN lN : List Nat}
/-- what `Turn.kin` gives: `R` stays in use -/
structure Turned (D D' : Disk) (V : Vol) (d : Path) (c t : Nat) (l gone come : List Nat) : Prop where
  kin : ∃ k' l' R, Kin D' V [c] k' l' ∧ l.Perm (R ++ gone) ∧ l'.Perm (R ++ come)
  way : Way D' V d c t
  look : ∀ p, ¬ d <+: p → look D' V p c = look D V p c
theorem Turn.kin_all (T : Turn D D' V t P old new Q mine mine' fO fN kO lO kN lN) : ∀ (d : Path) {c k l}, Way D V d c t → Kin D V [c] k l → l.Nodup →
    (∀ a ∈ l, a ∉ mine ++ fO.flatten ++ lO → Keep D D' V a) → Turned D D' V d c t l (mine ++ fO.flatten ++ lO) (mine' ++ fN.flatten ++ lN)
  | [], c, k, l, w, K, s, q => by
    cases w; cases K with
    | cons h1 h2 h3 h4 h5 =>
      cases h5
      have := h1.symm.trans T.run; injection this with e; subst e
      obtain ⟨es, a1, a2⟩ := T.all; have := h2.symm.trans a1; injection this with e; subst e
      rw [a2] at h3 h4; rw [subs_append, subs_append] at h4
      obtain ⟨x, fQ, x1, x2, rfl⟩ := (mapM_append _ _ _ _).1 h3
      obtain ⟨fP, y, y1, y2, rfl⟩ := (mapM_append _ _ _ _).1 x1
      have := y2.symm.trans T.files; injection this with e; subst e
      obtain ⟨_, _, kQ, lQ, z1, z2, rfl, rfl⟩ := Kin.split _ h4
      obtain ⟨kP, lP, _, _, u1, u2, rfl, rfl⟩ := Kin.split _ z1
      obtain ⟨rfl, rfl⟩ := u2.det T.kin
      have cnt := List.nodup_iff_count.1 s
      simp only [List.flatten_append, List.append_nil] at q cnt
      have key : ∀ a, a ∈ fP.flatten ++ fQ.flatten ++ lP ++ lQ → Keep D D' V a := fun a m => q a (by simp only [List.mem_append] at m ⊢; grind) fun n => by
        have := cnt a; simp only [List.count_append] at this
        have m := List.count_pos_iff.2 m; have n := List.count_pos_iff.2 n; simp only [List.count_append] at m n; omega
      obtain ⟨es', b1, b2⟩ := T.all'
      refine ⟨⟨_, _, fP.flatten ++ fQ.flatten ++ lP ++ lQ, .cons (files := fP ++ fN ++ fQ) T.run' b1 ?_ (by rw [b2, subs_append, subs_append]; exact ((u1.same fun a m => key a (by simp [m])).append T.kin').append (z2.same fun a m => key a (by simp [m]))) .nil, ?_, ?_⟩, rfl, fun p h => absurd List.nil_prefix h⟩
      · rw [b2]; exact (mapM_append _ _ _ _).2 ⟨_, _, (mapM_append _ _ _ _).2 ⟨_, _, files_same y1 fun a m => key a (by simp [m]), T.files', rfl⟩, files_same x2 fun a m => key a (by simp [m]), rfl⟩
      · exact List.perm_iff_count.2 fun a => by simp only [List.flatten_append, List.count_append, List.append_nil]; omega
      · exact List.perm_iff_count.2 fun a => by simp only [List.flatten_append, List.count_append, List.append_nil]; omega
  | a :: d, c, k, l, ⟨es, e, w1, w2, w3, w4⟩, K, s, q => by
    cases K with
    | cons h1 h2 h3 h4 h5 =>
      cases h5
      have := w1.symm.trans h2; injection this with same; subst same
      have me := (List.mem_filter.1 (show e ∈ those a _ by rw [w2]; simp)).1
      obtain ⟨A, B, ab⟩ := List.append_of_mem me
      have hs : subs (es.filter counts) = subs A ++ ([cluster e] ++ subs B) := by
        rw [ab, show A ++ e :: B = A ++ ([e] ++ B) by simp, subs_append, subs_append]; congr 2; simp [subs, w3]
      rw [hs] at h4
      obtain ⟨kA, lA, _, _, z1, z2, rfl, rfl⟩ := Kin.split _ h4
      obtain ⟨kE, lE, kB, lB, u1, u2, rfl, rfl⟩ := Kin.split _ z2
      have cnt := List.nodup_iff_count.1 s
      simp only [List.append_nil] at q cnt
      have sE : lE.Nodup := List.nodup_iff_count.2 fun a => by have := cnt a; simp only [List.count_append] at this; omega
      have I := Turn.kin_all T d w4 u1 sE fun a m n => q a (by simp [m]) n
      obtain ⟨k', l', R, i1, i2, i3⟩ := I.kin
      rename_i mc files
      have key : ∀ a, a ∈ mc ++ files.flatten ++ lA ++ lB → Keep D D' V a := fun a m => q a (by simp only [List.mem_append] at m ⊢; grind) fun n => by
        have := cnt a; have p := i2.count_eq a
        have m := List.count_pos_iff.2 m; have n := List.count_pos_iff.2 n; rw [List.count_append] at p; simp only [List.count_append] at m n p this; omega
      have all' := (all_same _ _ _ h1 fun a m => key a (by simp [m])).trans h2
      refine ⟨⟨_, _, mc ++ files.flatten ++ lA ++ lB ++ R, .cons (run_same _ _ _ h1 fun a m => (key a (by simp [m])).1) all' (files_same h3 fun a m => key a (by simp [m])) (by rw [hs]; exact (z1.same fun a m => key a (by simp [m])).append (i1.append (u2.same fun a m => key a (by simp [m])))) .nil, ?_, ?_⟩, ⟨es, e, all', w2, w3, I.way⟩, ?_⟩
      · exact List.perm_iff_count.2 fun a => by have := i2.count_eq a; simp only [List.count_append, List.append_nil] at this ⊢; omega
      · exact List.perm_iff_count.2 fun a => by have := i3.count_eq a; simp only [List.count_append, List.append_nil] at this ⊢; omega
      · intro p hp; match p with
        | [] => rfl
        | b :: r =>
          rw [look_cons h2, look_cons all']
          by_cases ba : b = a
          · subst ba; rw [w2]; simp only [if_pos w3]
            exact I.look r fun h => hp (by simpa using h)
          · split
            · rename_i x hx
              have mx := List.mem_filter.1 (show x ∈ those b _ by rw [hx]; simp)
              have nx : x ≠ e := by
                rintro rfl; have := (List.mem_filter.1 (show x ∈ those a _ by rw [w2]; simp)).2; have m2 := mx.2
                simp only [decide_eq_true_eq] at this m2; exact ba (m2.symm.trans this)
              have mx := mx.1; rw [ab] at mx
              have mx : x ∈ A ∨ x ∈ B := by simp only [List.mem_append, List.mem_cons, nx, false_or] at mx; exact mx
              by_cases dx : isDir x
              · rw [if_pos dx, if_pos dx]
                rcases mx with mx | mx
                · obtain ⟨_, l2, g, g'⟩ := z1.sub (c := cluster x) (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨mx, by simpa using dx⟩, rfl⟩)
                  exact look_same r g fun a m => key a (by simp [g' m])
                · obtain ⟨_, l2, g, g'⟩ := u2.sub (c := cluster x) (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨mx, by simpa using dx⟩, rfl⟩)
                  exact look_same r g fun a m => key a (by simp [g' m])
              · rw [if_neg dx, if_neg dx]
                obtain ⟨f, f1, f2⟩ := mapM_mem _ _ _ h3 x (by rw [ab]; simp; grind)
                rw [body_same f2 fun a m => key a (by have := List.mem_flatten.2 ⟨f, f1, m⟩; simp only [List.mem_append]; grind)]
            · rfl
end
end Files
