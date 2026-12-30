-- SPDX-License-Identifier: GPL-2.0-only
import Entered
/-! # A full directory gets one more cluster, with the new entry in it. The number in the table that leads to this cluster is the switch. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
theorem run_more {D D' : Disk} {V : Vol} (ht : V.top ≤ 0x0FFFFFF7) {g : Nat} (og : ok V g) (eg : 0x0FFFFFF8 ≤ Fat.after D' V g) (k : Nat) : ∀ c r, run D V k c = some r → r.length < k → r.Nodup →
    (∀ a ∈ r, r.getLast? ≠ some a → Fat.after D' V a = Fat.after D V a) → (∀ a, r.getLast? = some a → Fat.after D' V a = g) → run D' V k c = some (r ++ [g]) := by
  induction k with
  | zero => intro c r h; unfold run at h; cases h
  | succ k ih =>
    intro c r h len nd same last; unfold run at h ⊢; split at h
    · rename_i o; rw [if_pos o]; split at h
      · injection h with h; subst h; have e := last c (by simp); have := og.2
        rw [e, if_neg (by omega)]; cases k with
        | zero => simp at len
        | succ k => unfold run; rw [if_pos og, if_pos eg]; rfl
      · rename_i z; simp only [Option.map_eq_some_iff] at h; obtain ⟨t, h1, rfl⟩ := h
        obtain ⟨t', rfl⟩ := run_head h1
        have nd := List.nodup_cons.1 nd
        have ne : (c :: Fat.after D V c :: t').getLast? ≠ some c := fun e => by
          rw [List.getLast?_cons_cons] at e; exact nd.1 (List.mem_of_getLast? e)
        rw [same c (by simp) ne, if_neg z, ih _ _ h1 (by simp at len ⊢; omega) nd.2 (fun a m q => same a (List.mem_cons_of_mem _ m) (by rw [List.getLast?_cons_cons]; exact q)) (fun a q => last a (by rw [List.getLast?_cons_cons]; exact q))]; rfl
    · cases h
section
variable {n : Nat} {D D' : Disk} {V : Vol} {d : Path} {t : Nat} {mine l : List Nat} {a : Name}
/-- the tree with a new entry, from the entries before and after -/
theorem entered_tree {mine' l' : List Nat} (H : Here n D V d t mine l) (H' : Here n D' V d t mine' l') (ha : a ∉ dots) (free : those a ((ends D V mine).filter counts) = []) {P Q : List (List UInt8)} {e : List UInt8} {N : Option Node}
    (e1 : (ends D V mine).filter counts = P ++ Q) (e2 : (ends D' V mine').filter counts = P ++ [e] ++ Q) (nm : e.take 11 = a) (W : what D' V e [] = N ∧ ∀ b r, what D' V e (b :: r) = none)
    (L : ∀ p, (¬ d <+: p ∨ ∃ b r, p = d ++ b :: r ∧ b ∉ [a]) → tree D' p = tree D p) : tree D' = put (tree D) (d ++ [a]) N := by
  rw [e1, those_append] at free; have fr2 := List.append_eq_nil_iff.1 free
  have T2 := fun r => H'.tree_name ha (es := [e]) (by rw [e2, those_mid fr2.1 fr2.2, those_one nm]) r
  refine put_tree L (by rw [H.tree_dir, H'.tree_dir]) ?_ fun b r => ?_
  · rw [T2]; simpa [Files.what] using W.1
  · rw [T2, H.tree_name ha (es := []) (by rw [e1, those_append, free])]
    have := W.2 b r; unfold Files.what at this; dsimp only; rw [this]
/-- **A new entry in a full directory** -/
theorem Here.stretch (H : Here n D V d t mine l) (ha : a ∉ dots) (free : those a ((ends D V mine).filter counts) = []) {e : List UInt8} {g : Nat} {cs : List Nat} {data : List UInt8} {N : Option Node} (P : Prepared D V a e cs data N) (el : e.length = 32) (dz : data.length ≤ cs.length * V.per * 512)
    (sg : (g :: cs).Nodup) (fr : ∀ c ∈ g :: cs, ok V c ∧ c ∉ l) {gs : List Writes} (rm : room a (slots D V mine) = none) (h : Files.enter D V mine a e (g :: cs) data = .ok gs) : Safe n D V gs (put (Files.tree D) (d ++ [a]) N) := by
  have F := H.fits; have ok1 := fun c m => (H.busy c m).1
  have full : (mine.length + 1) ≤ 4096 ∧ ∃ last, mine.getLast? = some last ∧ last ∈ mine := by
    unfold Files.enter at h; dsimp only at h; rw [rm] at h; dsimp only at h
    split at h
    · cases h
    · rename_i q; constructor
      · rw [slots_places, List.length_map, places_len] at q
        have : (mine.length + 1) * 16 ≤ (mine.length + 1) * (V.per * 16) := Nat.mul_le_mul_left _ (by have := F.per; omega)
        rw [Nat.add_mul mine.length 1 (V.per * 16)] at this; omega
      · split at h
        · rename_i last _ hl; exact ⟨last, hl, List.mem_of_getLast? hl⟩
        · cases h
  obtain ⟨len, last, hl, lm⟩ := full
  unfold Files.enter at h; dsimp only at h; rw [rm] at h; dsimp only at h; rw [hl] at h
  split at h
  · cases h
  simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  have sc := List.nodup_cons.1 sg
  have og := (fr g (by simp)).1; have gl := (fr g (by simp)).2
  have fc := fun c m => fr c (List.mem_cons_of_mem g m)
  generalize hz : (List.range' (first V g) V.per).map (fun s => (s, if s = first V g then patch (List.replicate 512 0) 0 e else List.replicate 512 (0 : UInt8))) = zs
  have zm : ∀ w ∈ zs, (first V g ≤ w.1 ∧ w.1 < first V g + V.per) ∧ w.2 = if w.1 = first V g then patch (List.replicate 512 0) 0 e else List.replicate 512 (0 : UInt8) := fun w m => by
    rw [← hz] at m; obtain ⟨s, s1, rfl⟩ := List.mem_map.1 m; exact ⟨by simpa [List.mem_range'_1] using s1, rfl⟩
  have hnew : (links [g] ++ links cs).map (·.1) = g :: cs := by rw [List.map_append, links_nodup, links_nodup]; rfl
  generalize hnw : links [g] ++ links cs = new at *
  have lf : ∀ x ∈ new, x.1 < V.top ∧ x.1 ∉ l := fun x m => by
    have : x.1 ∈ g :: cs := by rw [← hnew]; exact List.mem_map.2 ⟨x, m, rfl⟩
    exact ⟨(fr _ this).1.2, (fr _ this).2⟩
  -- the preparation: nobody sees it
  have tb := F.table
  have Iz : ∀ w ∈ zs, Idle D V l w := fun w m => by
    have z := (zm w m).1; have b := F.behind g; have b1 := F.top; have c0 := Nat.mul_le_mul_right (le (D 0) 36 4) (Nat.pos_of_ne_zero F.copies)
    exact ⟨by omega, fun c m e => by have := (ok1 c m).2; omega, fun c m q => gl (F.apart (ok1 c m) og q.1 q.2 z.1 z.2 ▸ m)⟩
  have pz : (patch (List.replicate 512 (0 : UInt8)) 0 e).length = 512 := by rw [patch_len (by simp; omega)]; simp
  have Gz : Good n zs := fun w m => by
    have z := zm w m; have := F.cluster og z.1.1 z.1.2
    refine ⟨this.1, this.2, ?_⟩; rw [z.2]; split
    · exact pz
    · simp
  have I := Idle.append (Idle.append (Idle.append Iz (content_idle F ok1 fc data)) (table_idle F ok1 rfl H.full (fun _ _ => rfl) lf)) (unknown_idle F ok1)
  have G := ((Gz.append (content_good F (fun c m => (fc c m).1) data)).append (table_good F H.full rfl fun x m => (lf x m).1)).append (unknown_good F)
  have cls : ∀ w ∈ zs ++ content V cs data ++ table D V new ++ unknown D V, w ∈ content V cs data ∨ w ∈ table D V new ∨ w ∈ unknown D V ∨ ∃ c, ok V c ∧ c ∉ cs ∧ first V c ≤ w.1 ∧ w.1 < first V c + V.per := fun w m => by
    simp only [List.mem_append] at m; rcases m with ((m | m) | m) | m
    · exact .inr (.inr (.inr ⟨g, og, sc.1, (zm w m).1⟩))
    · exact .inl m
    · exact .inr (.inl m)
    · exact .inr (.inr (.inl m))
  have ln : links cs ⊆ new := fun x m => by rw [← hnw]; exact List.mem_append_right _ m
  have sn : (new.map (·.1)).Nodup := by rw [hnew]; exact sg
  have HD := P _ new (fun x m => (lf x m).1) sn ln (fun _ m => by simp [m]) (fun _ m => by simp [m]) cls
  obtain ⟨A, -, -⟩ := filled F H.top sc.2 (fun c m => (fc c m).1) dz (G := D) (fun x m => (lf x m).1) sn ln (fun _ m => by simp [m]) (fun _ m => by simp [m]) cls
  have ag := A (g, 0x0FFFFFFF) (by rw [← hnw]; simp [links]) (show 0x0FFFFFFF < 2 ^ 28 by decide); dsimp only at ag
  -- the sectors of the new cluster
  have Sz : ∀ i, first V g ≤ i → i < first V g + V.per → carry D (zs ++ content V cs data ++ table D V new ++ unknown D V) i = if i = first V g then patch (List.replicate 512 0) 0 e else List.replicate 512 0 := fun i i1 i2 => by
    have m0 : ∃ b, (i, b) ∈ zs := ⟨_, by rw [← hz]; exact List.mem_map.2 ⟨i, by simp [List.mem_range'_1, i1, i2], rfl⟩⟩
    have m := carry_hit (zs ++ content V cs data ++ table D V new ++ unknown D V) D i (m0.imp fun b m => by simp [m])
    have ct := content_idle (l := [g]) F (by simpa using og) (cs := cs) (fun c m => ⟨(fc c m).1, fun q => sc.1 (by simp at q; exact q ▸ m)⟩) data
    have un := unknown_idle (l := [g]) F (by simpa using og)
    have b := F.behind g
    simp only [List.mem_append] at m; rcases m with ((m | m) | m) | m
    · exact (zm _ m).2
    · exact absurd ⟨i1, i2⟩ ((ct _ m).data g (by simp))
    · have := table_place F (fun x m => (lf x m).1) m; dsimp only at this; omega
    · exact absurd ⟨i1, i2⟩ ((un _ m).data g (by simp))
  refine .first (fun D' Q => by obtain ⟨T, _, H', _⟩ := H.idle I G Q; exact ⟨T, H'.sound⟩) ?_
  obtain ⟨T1, l1, H1, m1⟩ := H.idle I G (carry_part D _)
  obtain ⟨S1, S2⟩ := H.idle_same I (carry_part D _)
  generalize carry D (zs ++ content V cs data ++ table D V new ++ unknown D V) = D1 at *
  have F1 := H1.fits; have ok2 := fun c m => (H1.busy c m).1
  have ol := (H1.busy last (H1.mine_sub lm)).1
  have one : ∀ x ∈ [(last, g)], x.1 < V.top := by simpa using ol.2
  have G2 := table_good F1 H1.full rfl one
  have c0 := Nat.mul_le_mul_right (le (D1 0) 36 4) (Nat.pos_of_ne_zero F1.copies)
  -- a stop before the sector with the link is written
  have before : ∀ D', Part D1 (table D1 V [(last, g)]) D' → D' (V.table + last / 128) = D1 (V.table + last / 128) → Files.tree D' = Files.tree D1 ∧ Files.sound n D' V = true := fun D' Q e => by
    have Q' : Part D1 ((table D1 V [(last, g)]).filter fun w => w.1 ≠ V.table + last / 128) D' := fun i => (Q i).elim .inl fun m => by
      by_cases k : i = V.table + last / 128
      · subst k; exact .inl e
      · exact .inr (List.mem_filter.2 ⟨m, by simpa using k⟩)
    have I2 : ∀ w ∈ (table D1 V [(last, g)]).filter fun w => w.1 ≠ V.table + last / 128, Idle D1 V l1 w := fun w m => by
      obtain ⟨m, k⟩ := List.mem_filter.1 m; have k : w.1 ≠ V.table + last / 128 := by simpa using k
      have tp := table_place F1 one m; have pos := G2 w m
      refine ⟨by omega, fun c mc e => ?_, fun c mc q => by have := F1.behind c; omega⟩
      have cl : c ≠ last := by intro q; rw [q] at e; exact k e
      exact (table_idle F1 (l := [c]) (by simpa using ok2 c mc) rfl H1.full (fun _ _ => rfl) (new := [(last, g)]) (by simpa using ⟨ol.2, Ne.symm cl⟩) w m).table c (by simp) e
    obtain ⟨T, _, H', _⟩ := H1.idle I2 (fun w m => G2 w (List.mem_filter.1 m).1) Q'; exact ⟨T, H'.sound⟩
  -- a stop after it
  have behind : ∀ D', Part D1 (table D1 V [(last, g)]) D' → (V.table + last / 128, D' (V.table + last / 128)) ∈ table D1 V [(last, g)] → Files.tree D' = put (Files.tree D1) (d ++ [a]) N ∧ Files.sound n D' V = true := fun D' Q hit => by
    have F' := part_full H1.full (fun w m => (G2 w m).2.2) Q
    have al : Fat.after D' V last = g := table_first F1 rfl H1.full one (by simp) ol.2 hit g (by simp) (by have := og.2; have := H.top; omega)
    have ao : ∀ c, ok V c → c ≠ last → Fat.after D' V c = Fat.after D1 V c := fun c o k => by
      rcases Q (V.table + c / 128) with q | q
      · unfold Fat.after; rw [q]
      · exact (table_idle F1 (l := [c]) (by simpa using o) rfl H1.full (fun _ _ => rfl) (new := [(last, g)]) (by simpa using ⟨ol.2, Ne.symm k⟩) _ q).table c (by simp) rfl
    have sec : ∀ c, ok V c → ∀ i, first V c ≤ i → D' i = D1 i := fun c o i h => (Q i).resolve_right fun m => by have := table_place F1 one m; have := F1.behind c; dsimp only at *; omega
    have z0 : D' 0 = D1 0 := (Q 0).resolve_right fun m => by have := (G2 _ m).1; dsimp only at this; omega
    have Kp : ∀ c, ok V c → c ≠ last → Keep D1 D' V c := fun c o k => ⟨ao c o k, fun i i1 _ => sec c o i i1⟩
    have gm : g ∉ mine := fun m => gl (H.mine_sub m)
    have g1 : g ∉ l1 := fun m => gl ((m1 g).1 m)
    have ne : ∀ c ∈ g :: cs, c ≠ last := fun c m e => (fr c m).2 (H.mine_sub (e ▸ lm))
    have r' : Files.run D' V 4096 t = some (mine ++ [g]) := by
      refine run_more (by have := H.top; omega) og (by rw [ao g og (ne g (by simp)), ag]; decide) _ _ _ H1.run (by omega) H1.mine_single (fun c m k => ao c (ok2 c (H1.mine_sub m)) fun e => k (by rw [e]; exact hl)) fun c k => ?_
      have := hl.symm.trans k; injection this with this; rw [← this]; exact al
    -- the rows
    have alive : ((places V mine).map (row D1)).all live = true := by
      have := room_none rm; rw [slots_places] at this
      simp only [List.all_map, List.all_eq_true, Function.comp]; intro q m
      have h := this ⟨q.1, q.2, row D q⟩ (List.mem_map.2 ⟨q, m, rfl⟩); unfold row at h ⊢; rw [S2 q m]; exact h
    have rows : (places V mine).map (row D') = (places V mine).map (row D1) := List.map_congr_left fun q m => by
      obtain ⟨⟨c, c1, c2, c3⟩, _⟩ := places_mem.1 m; unfold row; rw [sec c (ok2 c (H1.mine_sub c1)) _ c2]
    have ends1 : ends D1 V mine = (places V mine).map (row D1) := while_all _ alive
    have pg : ∃ Z, places V [g] = (first V g, 0) :: (first V g, 1) :: Z := by
      have : V.per = V.per - 1 + 1 := by have := F.per; omega
      unfold places; rw [List.flatMap_singleton, this, List.range'_succ, List.flatMap_cons]; exact ⟨_, rfl⟩
    obtain ⟨Z, pg⟩ := pg
    have s0 : D' (first V g) = patch (List.replicate 512 0) 0 e := by rw [sec g og _ (Nat.le_refl _), Sz _ (Nat.le_refl _) (by have := F.per; omega), if_pos rfl]
    have rep : (List.replicate 512 (0 : UInt8)).length = 512 := List.length_replicate
    have w0 : row D' (first V g, 0) = e := by
      unfold row; rw [s0, show patch (List.replicate 512 (0 : UInt8)) 0 e = patch (List.replicate 512 0) (32 * 0) e from rfl, ent_patch0 rep (by omega) (by omega), if_pos rfl]
      exact patch_whole (by rw [el, ent_len rep (by omega)])
    have w1 : live (row D' (first V g, 1)) = false := by
      unfold row; rw [s0, show patch (List.replicate 512 (0 : UInt8)) 0 e = patch (List.replicate 512 0) (32 * 0) e from rfl, ent_patch0 rep (by omega) (by omega), if_neg (by omega)]; show live (ent (List.replicate 512 0) 1) = false; decide +kernel
    have ends2 : ends D' V (mine ++ [g]) = ends D1 V mine ++ [e] := by
      rw [ends1]; unfold ends; rw [places_append, List.map_append, rows, while_app alive, pg, List.map_cons, List.map_cons, w0, List.takeWhile_cons, if_pos HD.live, List.takeWhile_cons, if_neg (by simp [w1])]
    obtain ⟨fN, kN, lN, o1, o2, o3⟩ := HD.owns
    have e1 : (ends D1 V mine).filter counts = (ends D1 V mine).filter counts ++ [] := by simp
    have e2 : (ends D' V (mine ++ [g])).filter counts = (ends D1 V mine).filter counts ++ [e] ++ [] := by rw [ends2, List.filter_append, List.filter_cons_of_pos HD.counts]; simp
    have csK : ∀ c ∈ cs, Keep D1 D' V c := fun c m => Kp c (fc c m).1 (ne c (by simp [m]))
    have T : Turn D1 D' V t ((ends D1 V mine).filter counts) [] [e] [] mine (mine ++ [g]) [] fN [] [] kN lN :=
      ⟨H1.run, ⟨_, all_rows _ _ _ H1.run, by simp⟩, rfl, .nil, r', ⟨_, all_rows _ _ _ r', e2⟩, files_same o1 fun c m => csK c (by rw [← o3]; simp [m]), o2.same fun c m => csK c (by rw [← o3]; simp [m])⟩
    have cg : mine ++ [g] ++ fN.flatten ++ lN = mine ++ (g :: cs) := by rw [List.append_assoc, List.append_assoc, o3]; rfl
    obtain ⟨l', H', _, _, L⟩ := H1.turn T F' z0 (fun c m k => Kp c (ok2 c m) fun q => k (by simp [q, lm]))
      (by rw [cg, List.nodup_append]; exact ⟨H.mine_single, sg, fun x m y m' q => (fr y m').2 (H.mine_sub (q ▸ m))⟩)
      (fun c m => by
        rw [cg] at m; rcases List.mem_append.1 m with m | m
        · exact .inl (by simp [m])
        · exact .inr fun q => (fr c m).2 ((m1 c).1 q))
    exact ⟨entered_tree H1 H' ha (by rw [rows_move S2]; exact free) e1 e2 HD.name (HD.what D' csK) fun p h => L p (h.imp_right fun ⟨b, r, h1, h2⟩ => ⟨b, r, h1, by simp, by simpa [HD.name] using Ne.symm (by simpa using h2)⟩), H'.sound⟩
  rw [← T1]
  have last' : ∀ D', Part D1 (table D1 V [(last, g)]) D' → (Files.tree D' = Files.tree D1 ∨ Files.tree D' = put (Files.tree D1) (d ++ [a]) N) ∧ Files.sound n D' V = true := fun D' Q => by
    rcases Q (V.table + last / 128) with q | q
    · obtain ⟨x, y⟩ := before D' Q q; exact ⟨.inl x, y⟩
    · obtain ⟨x, y⟩ := behind D' Q q; exact ⟨.inr x, y⟩
  refine ⟨fun D' q => ?_, ?_⟩
  · rcases q with q | q
    · exact last' D' q
    · have q : D' = carry D1 (table D1 V [(last, g)]) := q; subst q; exact last' _ (carry_part _ _)
  · obtain ⟨b, hb⟩ := table_has F1 (E := D1) rfl (new := [(last, g)]) (x := (last, g)) (by simp) ol.2
    exact (behind _ (carry_part _ _) (carry_hit _ _ _ ⟨b, hb⟩)).1
end
end Files
