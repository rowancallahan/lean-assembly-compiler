-- SPDX-License-Identifier: GPL-2.0-only
import Swapped
/-! # Append, if it fits into the last cluster: the bytes go behind the end of the file, which nobody reads; then the size in the entry. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
/-! ## Bytes of a list of sectors -/
theorem flat_len {D : Disk} (F : Full D) (S : List Nat) : (S.flatMap D).length = S.length * 512 := by
  induction S with
  | nil => rfl
  | cons s S ih => rw [List.flatMap_cons, List.length_append, ih, F, List.length_cons]; omega
/-- the first `512 k + r` bytes depend on `k` sectors and `r` bytes of the next one -/
theorem flat_take {D D' : Disk} (F : Full D) (F' : Full D') {A B : List Nat} {r : Nat} (hr : r ≤ 512) (h : ∀ s ∈ A, D' s = D s) (k : ∀ s, B.head? = some s → (D' s).take r = (D s).take r) :
    ((A ++ B).flatMap D').take (A.length * 512 + r) = ((A ++ B).flatMap D).take (A.length * 512 + r) := by
  rw [List.flatMap_append, List.flatMap_append, flatMap_same D' D A h, ← flat_len F A, List.take_length_add_append, List.take_length_add_append]; congr 1
  cases B with
  | nil => rfl
  | cons s B => rw [List.flatMap_cons, List.flatMap_cons, List.take_append_of_le_length (by rw [F']; exact hr), List.take_append_of_le_length (by rw [F]; exact hr)]; exact k s rfl
theorem bytes_flat (D : Disk) (V : Vol) (cs : List Nat) : cs.flatMap (Fat.bytes D V) = (cs.flatMap fun c => List.range' (first V c) V.per).flatMap D := by
  rw [List.flatMap_assoc]; rfl
section
variable {n : Nat} {D D' : Disk} {V : Vol} {d : Path} {t : Nat} {mine l : List Nat} {a : Name} {X Y : List (Nat × Nat)} {p : Nat × Nat}
/-- **Only bytes in the clusters of one file change, and none that is read**: the same tree -/
theorem Here.within (H : Here n D V d t mine l) (W : Found D V mine a X Y p) (ha : a ∉ dots) (U : those a ((ends D V mine).filter counts) = [row D p]) (nd : ¬ isDir (row D p)) {old : List Nat} (ho : own D V (row D p) = some old)
    (f' : Full D') (z : D' 0 = D 0) (aft : ∀ c, ok V c → Fat.after D' V c = Fat.after D V c) (sec : ∀ c, ok V c → c ∉ old → Keep D D' V c) (b : (old.flatMap (Fat.bytes D' V)).take (le (row D p) 28 4) = (old.flatMap (Fat.bytes D V)).take (le (row D p) 28 4)) :
    Files.tree D' = Files.tree D ∧ (∃ l', Here n D' V d t mine l') ∧ ∀ q ∈ places V mine, D' q.1 = D q.1 := by
  obtain ⟨_, P, Q, e, _⟩ := H.in_place W ha (qs := []) (new := [0xE5]) (fun _ m => by simp at m) (fun _ m => by simp at m) (by simp) (gone_kind (by rw [H.row_len W.at_p]; omega)).1
  rw [List.filter_cons_of_pos (counts_of W.listed (W.name ▸ ha))] at e; change _ = P ++ [row D p] ++ Q at e
  obtain ⟨fO, kO, lO, o1, o2, sg, sub, dis⟩ := H.parts e
  have : fO = [old] := by simp [ho] at o1; exact o1.symm
  subst this
  have sx : subs [row D p] = [] := by unfold subs; rw [List.filter_cons_of_neg (by simpa using nd)]; rfl
  rw [sx] at o2; cases o2; simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at sg sub dis
  have rows : ∀ q ∈ places V mine, D' q.1 = D q.1 := fun q m => by
    obtain ⟨⟨c, c1, c2, c3⟩, _⟩ := places_mem.1 m; exact (sec c (H.busy c (H.mine_sub c1)).1 fun q => dis c q c1).2 _ c2 c3
  have r' : Files.run D' V 4096 t = some mine := run_same _ _ _ H.run fun c m => aft c (H.busy c (H.mine_sub m)).1
  have o' : own D' V (row D p) = some old := own_same ho fun c m => aft c (own_ok ho c m)
  have T : Turn D D' V t P [row D p] [row D p] Q mine mine [old] [old] [] [] [] [] :=
    ⟨H.run, ⟨_, all_rows _ _ _ H.run, e⟩, by simp [ho], by rw [sx]; exact .nil, r', ⟨_, all_rows _ _ _ r', by rw [rows_move rows]; exact e⟩, by simp [o'], by rw [sx]; exact .nil⟩
  obtain ⟨l', H', m1, _, L⟩ := H.turn T f' z (fun c m k => sec c (H.busy c m).1 fun q => k (by simp [q]))
    (by simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; rw [List.nodup_append]; exact ⟨H.mine_single, sg, fun x m y m' q => dis y m' (q ▸ m)⟩) (fun _ m => .inl m)
  refine ⟨funext fun q => ?_, ⟨l', H'⟩, rows⟩
  by_cases h : d <+: q
  · obtain ⟨r, rfl⟩ := h; cases r with
    | nil => rw [List.append_nil, H.tree_dir, H'.tree_dir]
    | cons c r =>
      by_cases ca : c = a
      · subst ca
        rw [H.tree_name ha U, H'.tree_name ha (es := [row D p]) (by rw [rows_move rows]; exact U)]
        simp only [if_neg nd]; rw [body_of o', body_of ho, b]
      · exact L _ (.inr ⟨c, r, rfl, by simpa [W.name] using Ne.symm ca, by simpa [W.name] using Ne.symm ca⟩)
  · exact L q (.inl h)
end
/-! ## The new bytes -/
/-- the sectors `B` get the bytes from place `512 |A|` on: what was before `size` stays, also if only a part of it is written -/
theorem grown_part {D D' : Disk} (F : Full D) (F' : Full D') {A B C : List Nat} (sg : (A ++ B ++ C).Nodup) {size : Nat} (hs : size ≤ (A ++ B ++ C).length * 512) (hA : A.length = size / 512) {more : List UInt8}
    (P : Part D (B.zip (sectors ((((A ++ B ++ C).flatMap D).take size ++ more).drop (512 * A.length)) B.length)) D') : ((A ++ B ++ C).flatMap D').take size = ((A ++ B ++ C).flatMap D).take size := by
  have e : size = A.length * 512 + size % 512 := by omega
  have out : ∀ s, s ∉ B → D' s = D s := fun s h => (P s).resolve_right fun m => h (List.of_mem_zip m).1
  have sgA : ∀ s ∈ A, s ∉ B := fun s m q => by rw [List.append_assoc, List.nodup_append] at sg; exact sg.2.2 s m s (by simp [q]) rfl
  have key := flat_take F F' (A := A) (B := B ++ C) (r := size % 512) (by omega) (fun s m => out s (sgA s m)) (fun s h => ?_)
  · rw [← e, ← List.append_assoc] at key; exact key
  cases B with
  | nil => rw [out s (by simp)]
  | cons b B =>
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h; subst h
    rcases P b with q | q
    · rw [q]
    · rw [List.length_cons, sectors, List.zip_cons_cons, List.mem_cons] at q
      rcases q with q | q
      · injection q with _ q; rw [q]
        have c1 : (((A ++ b :: B ++ C).flatMap D).take size ++ more).drop (512 * A.length) = (((b :: B ++ C).flatMap D).take (size % 512)) ++ more := by
          have l : 512 * A.length ≤ (((A ++ b :: B ++ C).flatMap D).take size).length := by rw [List.length_take, flat_len F]; omega
          rw [List.drop_append_of_le_length l]; congr 1
          rw [List.append_assoc, List.flatMap_append, show 512 * A.length = (A.flatMap D).length by rw [flat_len F]; omega]
          conv => lhs; rw [show size = (A.flatMap D).length + size % 512 by rw [flat_len F]; exact e]
          rw [List.take_length_add_append, List.drop_left]
        rw [c1]; have r : (((b :: B ++ C).flatMap D).take (size % 512)) = (D b).take (size % 512) := by
          rw [List.cons_append, List.flatMap_cons, List.take_append_of_le_length (by rw [F]; omega)]
        have lr : ((D b).take (size % 512)).length = size % 512 := by rw [List.length_take, F]; omega
        rw [r, List.take_append_of_le_length (by rw [List.length_take, List.length_append, lr]; omega), List.take_take, Nat.min_eq_left (by omega), List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      · exact absurd (List.of_mem_zip q).1 (by rw [List.append_assoc, List.nodup_append, List.cons_append, List.nodup_cons] at sg; exact fun m => sg.2.1.1 (by simp [m]))
/-- all of it written: the new content -/
theorem grown_all {D : Disk} (F : Full D) {A B C : List Nat} (sg : (A ++ B ++ C).Nodup) {data : List UInt8} (h1 : (A.flatMap D) = data.take (512 * A.length)) (h2 : 512 * A.length ≤ data.length) (h3 : data.length ≤ (A.length + B.length) * 512) :
    ((A ++ B ++ C).flatMap (carry D (B.zip (sectors (data.drop (512 * A.length)) B.length)))).take data.length = data := by
  generalize hg : B.zip (sectors (data.drop (512 * A.length)) B.length) = g
  have out : ∀ s, s ∉ B → carry D g s = D s := fun s h => (carry_part D g s).resolve_right fun m => h (by rw [← hg] at m; exact (List.of_mem_zip m).1)
  have sg := List.nodup_append.1 (List.append_assoc A B C ▸ sg)
  have eA : A.flatMap (carry D g) = data.take (512 * A.length) := by rw [← h1]; exact flatMap_same _ _ _ fun s m => out s fun q => sg.2.2 s m s (by simp [q]) rfl
  have eB : B.flatMap (carry D g) = (sectors (data.drop (512 * A.length)) B.length).flatten := by
    rw [List.flatMap_def, map_zip (carry D g) B (sectors (data.drop (512 * A.length)) B.length) (by rw [sectors_length]) fun x m => ?_]
    obtain ⟨i, b⟩ := x; have h : (i, carry D g i) ∈ B.zip (sectors (data.drop (512 * A.length)) B.length) := by rw [hg]; exact carry_hit g D i ⟨b, hg ▸ m⟩
    exact zip_fst _ _ (List.nodup_append.1 sg.2.1).1 _ _ _ h m
  rw [List.flatMap_append, List.flatMap_append, eA, eB, List.append_assoc]
  have lt : (data.take (512 * A.length)).length = 512 * A.length := by rw [List.length_take]; omega
  have ld : (data.drop (512 * A.length)).length = data.length - 512 * A.length := List.length_drop
  have lf : (sectors (data.drop (512 * A.length)) B.length).flatten.length = B.length * 512 := by
    rw [List.length_flatten, List.map_congr_left (g := fun _ => 512) fun b m => sectors_len _ _ b m, List.map_const', List.sum_replicate_nat, sectors_length]
  conv => lhs; rw [show data.length = (data.take (512 * A.length)).length + (data.drop (512 * A.length)).length by rw [lt, ld]; omega]
  rw [List.take_length_add_append, List.take_append_of_le_length (by rw [lf, ld]; omega), sectors_flat _ _ (by rw [ld]; omega), List.take_append_drop]
/-- the sectors of a chain, cut before sector `k` and behind the next `m` -/
theorem cut_last {V : Vol} {old : List Nat} (ne : old ≠ []) {k m : Nat} (h1 : (old.length - 1) * V.per ≤ k) (h2 : k + m ≤ old.length * V.per) :
    ∃ A C, (old.flatMap fun c => List.range' (first V c) V.per) = A ++ List.range' (first V (old.getLastD 0) + (k - (old.length - 1) * V.per)) m ++ C ∧ A.length = k := by
  have e : old = old.dropLast ++ [old.getLastD 0] := by rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne]; exact (List.dropLast_concat_getLast ne).symm
  have len : 0 < old.length := List.length_pos_iff.2 ne
  have c3 : old.length * V.per = (old.length - 1) * V.per + V.per := by
    conv => lhs; rw [show old.length = old.length - 1 + 1 by omega, Nat.add_mul, Nat.one_mul]
  generalize hx : first V (old.getLastD 0) = x at *; generalize hj : k - (old.length - 1) * V.per = j
  refine ⟨(old.dropLast.flatMap fun c => List.range' (first V c) V.per) ++ List.range' x j, List.range' (x + j + m) (V.per - j - m), ?_, ?_⟩
  · conv => lhs; rw [e]
    rw [List.flatMap_append, List.flatMap_singleton, hx, List.append_assoc, List.append_assoc]; congr 1
    rw [show List.range' (x + j) m ++ List.range' (x + j + m) (V.per - j - m) = List.range' (x + j) (m + (V.per - j - m)) by have := List.range'_append (s := x + j) (m := m) (n := V.per - j - m) (step := 1); simpa using this]
    have := List.range'_append (s := x) (m := j) (n := m + (V.per - j - m)) (step := 1); rw [Nat.one_mul] at this; rw [this]; congr 1; omega
  · rw [List.length_append, flat_range, List.length_dropLast, List.length_range']; omega
theorem cluster_lt (e : List UInt8) : le e 26 2 + le e 20 2 * 65536 < 2 ^ 32 := by
  have : ∀ i, le e i 2 < 65536 := fun i => by simp only [le]; have := (e.getD i 0).toNat_lt; have := (e.getD (i + 1) 0).toNat_lt; omega
  have a := this 26; have b := this 20; omega
section
variable {n : Nat} {D D' : Disk} {V : Vol} {d : Path} {t : Nat} {mine l : List Nat} {a : Name} {X Y : List (Nat × Nat)} {p : Nat × Nat}
/-- **A file gets longer** -/
theorem Here.longer (H : Here n D V d t mine l) {s : Slot} (he : s.e = row D (s.sector, s.at')) (W : Found D V mine a X Y (s.sector, s.at')) (ha : a ∉ dots) (U : those a ((ends D V mine).filter counts) = [row D (s.sector, s.at')])
    (nd : ¬ isDir s.e) {old : List Nat} (ho : own D V s.e = some old) {more : List UInt8} {gs : List Writes} (h : Files.longer D V s old more = .ok gs) : Safe n D V gs (put (Files.tree D) (d ++ [a]) (some (.file (body D V s.e ++ more)))) := by
  have F := H.fits; have ok1 := own_ok ho; have so := own_full F ho
  have bd : body D V s.e = (old.flatMap (Fat.bytes D V)).take (le s.e 28 4) := body_of ho
  unfold Files.longer at h; dsimp only at h; rw [← bd] at h
  -- the size is that of the content
  have sz : le s.e 28 4 ≤ old.length * V.per * 512 := by
    unfold own at ho; rw [if_neg nd] at ho; split at ho
    · omega
    · rw [chain_len _ _ _ ho]; exact clusters_enough F.per _
  have fl : (old.flatMap (Fat.bytes D V)).length = old.length * V.per * 512 := by rw [bytes_flat, flat_len H.full, flat_range]
  have bl : (body D V s.e).length = le s.e 28 4 := by rw [bd, List.length_take, fl]; omega
  split at h
  · cases h
  rename_i small; have small : le s.e 28 4 + more.length ≤ 900000 := by unfold most at small; omega
  generalize hdata : body D V s.e ++ more = data at *
  have dl : data.length = le s.e 28 4 + more.length := by rw [← hdata, List.length_append, bl]
  split at h
  · exact H.swap he W ha U nd ho (by omega) h
  rename_i ce; have ce : clusters V data.length = old.length := by simpa using ce
  cases h
  have H0 := H
  rw [he] at nd ho dl bd bl sz so hdata small ⊢; generalize hp : (s.sector, s.at') = p at *
  rw [show s.sector = p.1 by rw [← hp], show s.at' = p.2 by rw [← hp]]
  generalize hsz : le (row D p) 28 4 = size at *
  have l32 := H.row_len W.at_p
  generalize hg : (if more = [] then [] else (List.range' (first V (old.getLastD 0) + (size / 512 - (old.length - 1) * V.per)) ((data.length + 511) / 512 - size / 512)).zip (sectors (data.drop (512 * (size / 512))) ((data.length + 511) / 512 - size / 512))) = g
  have G : Good n g := by
    rw [← hg]; refine grown_good F ok1 ?_ ce so
    rcases more with _ | ⟨x, r⟩
    · exact .inl rfl
    · exact .inr (by rw [dl]; simp; omega)
  -- the writes lie in the clusters of the file, and what is read stays; at the end all is there
  have key : (∀ w ∈ g, ∃ c ∈ old, first V c ≤ w.1 ∧ w.1 < first V c + V.per) ∧ (∀ D', Part D g D' → Full D' → (old.flatMap (Fat.bytes D' V)).take size = (old.flatMap (Fat.bytes D V)).take size) ∧ (old.flatMap (Fat.bytes (carry D g) V)).take data.length = data := by
    by_cases mn : more = []
    · rw [if_pos mn] at hg; subst hg; subst mn; rw [List.append_nil] at hdata
      refine ⟨by simp, fun D' P _ => by rw [show D' = D from funext fun i => (P i).resolve_right (by simp)], ?_⟩
      rw [show carry D [] = D from rfl, ← hdata, bl]; exact bd.symm
    · rw [if_neg mn] at hg
      have pos : 0 < more.length := List.length_pos_iff.2 mn
      have enough := clusters_enough F.per data.length; rw [ce] at enough
      have ne : old ≠ [] := by rintro rfl; rw [List.length_nil, Nat.zero_mul, Nat.zero_mul] at enough; omega
      obtain ⟨A, C, S, lA⟩ := cut_last (V := V) ne (k := size / 512) (m := (data.length + 511) / 512 - size / 512) so (by omega)
      have sg := sectors_single F old (H.old W ha ho).1 ok1
      generalize hB : List.range' (first V (old.getLastD 0) + (size / 512 - (old.length - 1) * V.per)) ((data.length + 511) / 512 - size / 512) = B at *
      have lB : B.length = (data.length + 511) / 512 - size / 512 := by rw [← hB, List.length_range']
      have ls : (A ++ B ++ C).length = old.length * V.per := by rw [← S, flat_range]
      rw [← lB, ← lA] at hg; rw [S] at sg
      simp only [bytes_flat, S] at bd ⊢
      refine ⟨fun w m => ?_, fun D' P F' => ?_, ?_⟩
      · rw [← hg] at m; have m := (List.of_mem_zip m).1; have : w.1 ∈ A ++ B ++ C := by simp [m]
        rw [← S] at this; simpa only [List.mem_flatMap, List.mem_range'_1] using this
      · refine grown_part H.full F' sg (by omega) lA (more := more) ?_
        rw [← bd, hdata, hg]; exact P
      · rw [← hg]; refine grown_all H.full sg ?_ (by omega) (by omega)
        rw [← hdata, bd, List.take_append_of_le_length (by rw [List.length_take, flat_len H.full]; omega), List.take_take, Nat.min_eq_left (by omega), List.append_assoc, List.flatMap_append, show 512 * A.length = (A.flatMap D).length by rw [flat_len H.full]; omega, List.take_left]
  obtain ⟨g1, g2, g3⟩ := key
  obtain ⟨sg, sub, dis⟩ := H.old W ha ho
  have near : ∀ D', Part D g D' → Full D' ∧ Files.tree D' = Files.tree D ∧ (∃ l', Here n D' V d t mine l') ∧ (∀ q ∈ places V mine, D' q.1 = D q.1) ∧ ∀ c, ok V c → Fat.after D' V c = Fat.after D V c := fun D' P => by
    have out : ∀ i, (∀ c ∈ old, ¬(first V c ≤ i ∧ i < first V c + V.per)) → D' i = D i := fun i h => (P i).resolve_right fun m => by obtain ⟨c, c1, c2⟩ := g1 _ m; exact h c c1 c2
    have F' := part_full H.full (fun w m => (G w m).2.2) P
    have c0 := Nat.mul_le_mul_right (le (D 0) 36 4) (Nat.pos_of_ne_zero F.copies); have b1 := F.top; have ft := F.table
    have aft : ∀ c, ok V c → Fat.after D' V c = Fat.after D V c := fun c o => by
      unfold Fat.after; rw [out _ fun e _ q => by have := F.behind e; have := o.2; omega]
    obtain ⟨T, H', R⟩ := H.within W ha U nd ho F' (out 0 fun c _ q => by have := F.behind c; omega) aft
      (fun c o k => ⟨aft c o, fun i i1 i2 => out i fun e e1 q => k (F.apart o (ok1 e e1) i1 i2 q.1 q.2 ▸ e1)⟩) (by rw [hsz]; exact g2 D' P F')
    exact ⟨F', T, H', R, aft⟩
  refine .first (fun D' P => by obtain ⟨_, T, ⟨_, H'⟩, _⟩ := near D' P; exact ⟨T, H'.sound⟩) ?_
  obtain ⟨F1, T1, ⟨l1, H1⟩, S2, S1⟩ := near _ (carry_part D g)
  generalize carry D g = D1 at *
  have W1 := W.move S2
  have rp : row D1 p = row D p := by unfold row; rw [S2 _ W.at_p]
  have hc : cluster (row D p) < 2 ^ 32 := by unfold cluster; exact cluster_lt _
  generalize hx : points (row D p) (cluster (row D p)) data.length = x
  have xl : x.length = 32 := hx ▸ points_len l32 _ _
  obtain ⟨k1, k2, k3, k4⟩ := points_kind l32 (cluster (row D p)) data.length
  have k5 := points_size l32 (cluster (row D p)) (show data.length < 2 ^ 32 by omega); have k6 := points_cluster l32 data.length hc
  rw [hx] at k1 k2 k3 k4 k5 k6
  have pw : patch (row D1 p) 0 x = x := patch_whole (by rw [rp, xl, l32])
  have cx : [patch (row D1 p) 0 x].filter counts = [x] := by rw [pw, List.filter_cons_of_pos (counts_of (by rw [k2]; exact W.listed) (by rw [k4, W.name]; exact ha))]; rfl
  have nx : ¬ isDir x := fun q => nd (k3.1 q)
  have od : own D V x = some old := by
    have h0 := ho; unfold own at h0 ⊢; rw [if_neg nd, hsz] at h0; rw [if_neg nx, k5, k6]; split
    · rename_i e; rw [if_pos (by omega)] at h0; exact h0
    · rename_i e; have ne : clusters V data.length ≠ 0 := fun q => e (clusters_zero F.per q)
      split at h0
      · split at h0
        · cases h0; exact absurd ce ne
        · cases h0
      · have := chain_len _ _ _ h0; rw [← ce] at this; unfold clusters at this; rw [← this] at h0; exact h0
  have ox : own D1 V x = some old := own_same od fun c m => S1 c (ok1 c m)
  have o1 : own D1 V (row D p) = some old := own_same ho fun c m => S1 c (ok1 c m)
  have sx : ∀ e, ¬ isDir e → subs [e] = [] := fun e q => by unfold subs; rw [List.filter_cons_of_neg (by simpa using q)]; rfl
  obtain ⟨⟨l2, H2, m2, L⟩, _, _, P, Q, u1, u2, e1, e2⟩ := H1.replace W1 ha (by rw [rows_move S2, rp]; exact U) (qs := []) (fun _ m => by simp at m) (fun _ m => by simp at m)
    (new := x) (by omega) (by rw [pw, k1]; exact W.live) (fO := [old]) (kO := []) (lO := []) (fN := [old]) (kN := []) (lN := []) (by rw [rp]; simp [o1])
    (by rw [rp, sx _ nd]; exact .nil) (by rw [cx]; simp [ox]) (by rw [cx, sx _ nx]; exact .nil) (by simpa using sg) (fun c m => .inl m) (ns := [a]) (by simp) (by rw [cx]; simp [k4, W.name])
  have sw : switched D1 p [] x = patch (D p.1) (32 * p.2) x := by unfold switched kills; rw [S2 _ W.at_p]; rfl
  obtain ⟨Z1, Z2, S3, S4⟩ := H1.sector W1.at_p (b := switched D1 p [] x) (H1.switched_len W1 (fun _ m => by simp at m) (by omega))
  rw [sw] at H2 L e2 S3 S4 Z1 Z2; rw [cx] at e2
  rw [← T1]
  refine .only H1.sound ?_ H2.sound
  refine put_tree L (by rw [H1.tree_dir, H2.tree_dir]) ?_ fun b r => ?_
  · rw [H2.tree_name ha (es := [x]) (by rw [e2, those_mid u1 u2, those_one (by rw [k4, W.name])])]
    simp only [List.not_mem_nil, false_and, exists_false, if_false, if_neg nx, if_true, Option.some.injEq, Node.file.injEq]
    rw [body_same ox fun c m => S4 c (ok1 c m) (dis c m), body_of ox, k5, g3]
  · rw [H2.tree_name ha (es := [x]) (by rw [e2, those_mid u1 u2, those_one (by rw [k4, W.name])]), H1.tree_name ha (es := [row D p]) (by rw [e1, those_mid u1 u2, rp, those_one W.name])]
    simp [nx, nd]
end
end Files
