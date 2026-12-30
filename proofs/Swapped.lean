-- SPDX-License-Identifier: GPL-2.0-only
import Changed
/-! # A file gets new content: into free clusters, then one entry, then the old clusters go. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
theorem clusters_enough {V : Vol} (h : 0 < V.per) (z : Nat) : z ≤ clusters V z * V.per * 512 := by
  unfold clusters; rw [Nat.mul_assoc]; generalize hm : V.per * 512 = m; have hm : 0 < m := by omega
  have a := Nat.div_add_mod (z + m - 1) m; have b := Nat.mod_lt (z + m - 1) hm
  rw [Nat.mul_comm m] at a; omega
theorem clusters_zero {V : Vol} (h : 0 < V.per) {z : Nat} (k : clusters V z = 0) : z = 0 := by
  have := clusters_enough h z; rw [k] at this; omega
theorem clusters_none {V : Vol} (h : 0 < V.per) : clusters V 0 = 0 := by
  unfold clusters; exact Nat.div_eq_of_lt (by omega)
theorem body_of {D : Disk} {V : Vol} {e : List UInt8} {cs : List Nat} (o : own D V e = some cs) : body D V e = (cs.flatMap (Fat.bytes D V)).take (le e 28 4) := by unfold body; rw [o]; rfl
/-- **What is on the disk after the preparation**: `cs` is a chain, and holds the content. `more`: other writes, not in these clusters and not in the table -/
theorem filled {n : Nat} {D : Disk} {V : Vol} (F : Fits n D V) (ht : V.top ≤ 65536) {cs : List Nat} (s : cs.Nodup) (k : ∀ c ∈ cs, ok V c) {data : List UInt8} (z : data.length ≤ cs.length * V.per * 512) {g : Writes} {G : Disk} {new : List (Nat × Nat)}
    (hn : ∀ x ∈ new, x.1 < V.top) (sn : (new.map (·.1)).Nodup) (ln : links cs ⊆ new)
    (g1 : content V cs data ⊆ g) (g2 : table D V new ⊆ g) (g3 : ∀ w ∈ g, w ∈ content V cs data ∨ w ∈ table D V new ∨ w ∈ unknown D V ∨ ∃ c, ok V c ∧ c ∉ cs ∧ first V c ≤ w.1 ∧ w.1 < first V c + V.per) :
    (∀ x ∈ new, x.2 < 2 ^ 28 → Fat.after (carry G g) V x.1 = x.2) ∧ (cs ≠ [] → chain (carry G g) V cs.length (cs.headD 0) = some cs) ∧ (cs.flatMap (Fat.bytes (carry G g) V)).take data.length = data := by
  have c0 := Nat.mul_le_mul_right (le (D 0) 36 4) (Nat.pos_of_ne_zero F.copies); have b1 := F.top
  have un : ∀ w ∈ unknown D V, w.1 < V.table := fun w m => by
    unfold unknown at m; dsimp only at m; split at m
    · rename_i h; simp only [List.mem_singleton] at m; subst m; exact h.2.1
    · simp at m
  have A : ∀ x ∈ new, x.2 < 2 ^ 28 → Fat.after (carry G g) V x.1 = x.2 := fun x m l => by
    refine carry_after F rfl F.full hn sn (c := x.1) (a := x.2) m l g2 fun b h => ?_
    have x1 := hn x m
    rcases g3 _ h with h | h | h | ⟨c, _, _, h, _⟩
    · unfold content at h; have h := (List.of_mem_zip h).1; simp only [List.mem_flatMap, List.mem_range'_1] at h; obtain ⟨c, c1, c2, c3⟩ := h
      have := F.behind c; omega
    · exact h
    · have := un _ h; dsimp only at this; omega
    · have := F.behind c; dsimp only at h; omega
  refine ⟨A, fun ne => ?_, ?_⟩
  · exact links_chain (by omega) cs ne k fun x m => A x (ln m) (links_snd (by omega) cs k x m)
  · refine carry_content F s k z g1 fun c m i b i1 i2 h => ?_
    rcases g3 _ h with h | h | h | ⟨e, e1, e2, e3, e4⟩
    · exact h
    · have := table_place F hn h; have := F.behind c; dsimp only at *; omega
    · have := un _ h; have := F.behind c; dsimp only at *; omega
    · exact absurd (F.apart e1 (k c m) e3 e4 i1 i2) (fun q => e2 (q ▸ m))
/-- the sectors of `cs` hold what `content` says -/
theorem filled_sector {n : Nat} {D : Disk} {V : Vol} (F : Fits n D V) {cs : List Nat} (k : ∀ c ∈ cs, ok V c) {data : List UInt8} {g : Writes} {G : Disk} {new : List (Nat × Nat)}
    (hn : ∀ x ∈ new, x.1 < V.top) (g1 : content V cs data ⊆ g) (g3 : ∀ w ∈ g, w ∈ content V cs data ∨ w ∈ table D V new ∨ w ∈ unknown D V ∨ ∃ c, ok V c ∧ c ∉ cs ∧ first V c ≤ w.1 ∧ w.1 < first V c + V.per)
    {c i : Nat} (m : c ∈ cs) (i1 : first V c ≤ i) (i2 : i < first V c + V.per) (hit : ∃ b, (i, b) ∈ content V cs data) : (i, carry G g i) ∈ content V cs data := by
  rcases g3 _ (carry_hit g G i (hit.imp fun b h => g1 h)) with h | h | h | ⟨e, e1, e2, e3, e4⟩
  · exact h
  · have := table_place F hn h; have := F.behind c; dsimp only at *; omega
  · exact absurd ⟨i1, i2⟩ ((unknown_idle (l := cs) F k _ h).data c m)
  · exact absurd (F.apart e1 (k c m) e3 e4 i1 i2) (fun q => e2 (q ▸ m))
section
variable {n : Nat} {D D' : Disk} {V : Vol} {d : Path} {t : Nat} {mine l : List Nat} {a : Name} {X Y : List (Nat × Nat)} {p : Nat × Nat}
/-- **A file gets new content** -/
theorem Here.swap (H : Here n D V d t mine l) {s : Slot} (he : s.e = row D (s.sector, s.at')) (W : Found D V mine a X Y (s.sector, s.at')) (ha : a ∉ dots) (U : those a ((ends D V mine).filter counts) = [row D (s.sector, s.at')])
    (nd : ¬ isDir s.e) {old : List Nat} (ho : own D V s.e = some old) {data : List UInt8} (z : data.length < 2 ^ 32) {gs : List Writes} (h : Files.swap D V s old data = .ok gs) : Safe n D V gs (put (Files.tree D) (d ++ [a]) (some (.file data))) := by
  unfold Files.swap at h; dsimp only at h; split at h
  · cases h
  rename_i en; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  rw [he] at nd ho ⊢; generalize hp : (s.sector, s.at') = p at *
  rw [show s.sector = p.1 by rw [← hp], show s.at' = p.2 by rw [← hp]]
  have F := H.fits; have ok1 := fun c m => (H.busy c m).1
  generalize hnew : spare D V (clusters V data.length) = new at en ⊢
  have len : new.length = clusters V data.length := by
    have : (spare D V (clusters V data.length)).length ≤ clusters V data.length := by unfold spare; exact List.length_take_le _ _
    rw [hnew] at this; omega
  have fr : ∀ c ∈ new, ok V c ∧ c ∉ l := fun c m => by rw [← hnew] at m; exact ⟨spare_ok m, fun q => (H.busy c q).2 (spare_free m)⟩
  have sn : new.Nodup := hnew ▸ spare_single D V _
  have lf : ∀ x ∈ links new, x.1 < V.top ∧ x.1 ∉ l := fun x m => ⟨(fr _ (links_fst _ x m)).1.2, (fr _ (links_fst _ x m)).2⟩
  have I := Idle.append (Idle.append (content_idle F ok1 fr data) (table_idle F ok1 rfl H.full (fun _ _ => rfl) lf)) (unknown_idle F ok1)
  have G := ((content_good F (fun c m => (fr c m).1) data).append (table_good F H.full rfl fun x m => (lf x m).1)).append (unknown_good F)
  obtain ⟨-, C1, C2⟩ := filled F H.top sn (fun c m => (fr c m).1) (data := data) (by rw [len]; exact clusters_enough F.per _) (G := D) (g := content V new data ++ table D V (links new) ++ unknown D V) (new := links new)
    (fun x m => (lf x m).1) (by rw [links_nodup]; exact sn) (fun _ m => m) (fun _ m => by simp [m]) (fun _ m => by simp [m]) (fun w m => by simp only [List.mem_append] at m; grind)
  refine .first (fun D' P => by obtain ⟨T, _, H', _⟩ := H.idle I G P; exact ⟨T, H'.sound⟩) ?_
  obtain ⟨T1, l1, H1, m1⟩ := H.idle I G (carry_part D _)
  obtain ⟨S1, S2⟩ := H.idle_same I (carry_part D _); have K := H.idle_keep I (carry_part D _)
  have F1 := carry_full H.full G
  generalize carry D (content V new data ++ table D V (links new) ++ unknown D V) = D1 at *
  have W1 := W.move S2
  have rp : row D1 p = row D p := by unfold row; rw [S2 _ W.at_p]
  have l32 := H.row_len W.at_p
  have hc : new.headD 0 < 65536 := by
    cases new with
    | nil => simp
    | cons c r => have := (fr c (by simp)).1.2; have := H.top; simp only [List.headD_cons]; omega
  generalize hx : points (row D p) (new.headD 0) data.length = x
  have xl : x.length = 32 := hx ▸ points_len l32 _ _
  obtain ⟨k1, k2, k3, k4⟩ := points_kind l32 (new.headD 0) data.length
  have k5 := points_size l32 (new.headD 0) z; have k6 := points_cluster l32 data.length (show new.headD 0 < 2 ^ 32 by omega)
  rw [hx] at k1 k2 k3 k4 k5 k6
  have pw : patch (row D1 p) 0 x = x := patch_whole (by rw [rp, xl, l32])
  have cx : [patch (row D1 p) 0 x].filter counts = [x] := by rw [pw, List.filter_cons_of_pos (counts_of (by rw [k2]; exact W.listed) (by rw [k4, W.name]; exact ha))]; rfl
  have nx : ¬ isDir x := fun q => nd (k3.1 q)
  have ox : own D1 V x = some new := by
    unfold own; rw [if_neg nx, k5, k6]; split
    · rename_i e; have : new = [] := List.length_eq_zero_iff.1 (by rw [len, e, clusters_none F.per]); subst this; simp
    · rename_i e; have ne : new ≠ [] := fun q => e (clusters_zero F.per (by rw [← len, q]; rfl))
      have := C1 ne; rw [len] at this; exact this
  have sx : ∀ e, ¬ isDir e → subs [e] = [] := fun e q => by unfold subs; rw [List.filter_cons_of_neg (by simpa using q)]; rfl
  have sub : old ⊆ l := by
    obtain ⟨_, P, Q, e, _⟩ := H.in_place W ha (qs := []) (new := [0xE5]) (fun _ m => by simp at m) (fun _ m => by simp at m) (by simp) (gone_kind (by rw [l32]; omega)).1
    rw [List.filter_cons_of_pos (counts_of W.listed (W.name ▸ ha))] at e; change _ = P ++ [row D p] ++ Q at e
    obtain ⟨_, _, _, o1', _, _, s, _⟩ := H.parts e
    obtain ⟨g, g1, g2⟩ := mapM_mem _ _ _ o1' (row D p) (by simp)
    have := ho.symm.trans g2; injection this with e; subst e
    exact fun c m => s (List.mem_append_left _ (List.mem_flatten.2 ⟨_, g1, m⟩))
  obtain ⟨⟨l2, H2, m2, L⟩, _, _, P, Q, u1, u2, e1, e2⟩ := H1.replace W1 ha (by rw [rows_move S2, rp]; exact U) (qs := []) (fun _ m => by simp at m) (fun _ m => by simp at m)
    (new := x) (by omega) (by rw [pw, k1]; exact W.live) (fO := [old]) (kO := []) (lO := []) (fN := [new]) (kN := []) (lN := []) (by rw [rp]; exact files_same (D := D) (by simp [ho]) fun c m => K c (sub (by simpa using m)))
    (by rw [rp, sx _ nd]; exact .nil) (by rw [cx]; simp [ox]) (by rw [cx, sx _ nx]; exact .nil) (by simpa using sn) (fun c m => .inr fun q => (fr c (by simpa using m)).2 ((m1 c).1 q)) (ns := [a]) (by simp) (by rw [cx]; simp [k4, W.name])
  have sw : switched D1 p [] x = patch (D p.1) (32 * p.2) x := by unfold switched kills; rw [S2 _ W.at_p]; rfl
  obtain ⟨Z1, Z2, S3, S4⟩ := H1.sector W1.at_p (b := switched D1 p [] x) (H1.switched_len W1 (fun _ m => by simp at m) (by omega))
  rw [sw] at H2 L e2 S3 S4 Z1 Z2; rw [cx] at e2
  rw [← T1]
  refine .last H1.sound ?_ fun D' P' => ?_
  · refine put_tree L (by rw [H1.tree_dir, H2.tree_dir]) ?_ fun b r => ?_
    · rw [H2.tree_name ha (es := [x]) (by rw [e2, those_mid u1 u2, those_one (by rw [k4, W.name])])]
      simp only [List.not_mem_nil, false_and, exists_false, if_false, if_neg nx, if_true, Option.some.injEq, Node.file.injEq]
      rw [body_same ox fun c m => S4 c (fr c m).1 fun q => (fr c m).2 (H.mine_sub q), body_of ox, k5, C2]
    · rw [H2.tree_name ha (es := [x]) (by rw [e2, those_mid u1 u2, those_one (by rw [k4, W.name])]), H1.tree_name ha (es := [row D p]) (by rw [e1, those_mid u1 u2, rp, those_one W.name])]
      simp [nx, nd]
  · have hl2 : ∀ c ∈ l2, c ∉ old ∧ ok V c := fun c m => ⟨fun q => by
      have := (m2 c).1 m; simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at this
      exact this.elim (fun h => h.2 q) fun h => (fr c h).2 (sub q), (H2.busy c m).1⟩
    have ko : ∀ x ∈ old.map (·, 0), x.1 < V.top ∧ x.1 ∉ l2 := fun x m => by
      obtain ⟨c, c1, rfl⟩ := List.mem_map.1 m; exact ⟨(ok1 c (sub c1)).2, fun q => (hl2 c q).1 c1⟩
    have I2 := table_idle H2.fits (fun c m => (hl2 c m).2) Z2.symm F1 (fun c m => (S3 c (hl2 c m).2).symm) ko
    obtain ⟨T, _, H', _⟩ := H2.idle I2 (table_good H2.fits F1 Z2.symm fun x m => (ko x m).1) P'
    exact ⟨T, H'.sound⟩
end
end Files
