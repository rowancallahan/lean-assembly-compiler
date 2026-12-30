-- SPDX-License-Identifier: GPL-2.0-only
import NanoBytes
import Others
/-! # The orders of `change` write free clusters before blocks in use, and no block in use twice
So for the program it is the same whether a record is read on the old disk or on the one of then (`Tells` in NanoBytes.lean). -/
namespace Files
open Fat (Vol vol ok first le cluster isDir)
variable {n : Nat} {D : Disk} {V : Vol}
/-- the blocks of some groups -/
def blocks (gs : List Writes) : List Nat := gs.flatten.map (·.1)
theorem written_orders (gs : List Writes) : written (orders gs) = blocks gs := by
  have one : ∀ g : Writes, written (g.map fun (s, b) => .write s b) = g.map (·.1) := fun g => by
    induction g with
    | nil => rfl
    | cons w g ih => rw [List.map_cons, written, List.filterMap_cons]; simp only; rw [show List.filterMap _ _ = written (g.map fun (s, b) => .write s b) from rfl, ih]; rfl
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    unfold orders blocks at *; rw [List.filter_cons, List.flatten_cons, List.map_append, ← ih]; split
    · rw [List.flatMap_cons, written_append, written_append, one]; simp [written]
    · rename_i h; have : g = [] := by simpa using h
      subst this; rfl
theorem once_each (l : List Nat) : l.eraseDups.Nodup := by
  generalize hk : l.length = k
  induction k using Nat.strongRecOn generalizing l with
  | ind k ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      exact ⟨by simp, ih _ (by rw [← hk]; exact Nat.lt_succ_of_le (List.length_filter_le ..)) _ rfl⟩
/-! ## Free, in use, or before all clusters -/
def Quiet (D : Disk) (g : Writes) : Prop := ∀ w ∈ g, ¬Busy D w.1
theorem Quiet.append {g h : Writes} (a : Quiet D g) (b : Quiet D h) : Quiet D (g ++ h) := fun w m => (List.mem_append.1 m).elim (a w) (b w)
/-- quiet writes may come first -/
theorem quiet_first {l r : List Nat} (h : ∀ a ∈ l, ¬Busy D a) (p : r.Pairwise (Before D)) : (l ++ r).Pairwise (Before D) :=
  List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list fun a m b _ q => absurd q (h a m), p, fun a m b _ q => absurd q (h a m)⟩
/-- in front of all clusters: neither -/
theorem low_neither (F : Fits n D V) (hV : vol (D 0) = some V) {s : Nat} (h : s < V.table + le (D 0) 16 1 * le (D 0) 36 4) : ¬Busy D s ∧ ¬Free D s := by
  have g : ∀ W c, vol (D 0) = some W → first W c ≤ s → False := fun W c e q => by
    rw [hV] at e; injection e with e; subst e; have := F.behind c; omega
  exact ⟨fun ⟨W, c, e, _, _, q, _⟩ => g W c e q, fun ⟨W, c, e, _, _, q, _⟩ => g W c e q⟩
theorem busy_not_free (F : Fits n D V) (hV : vol (D 0) = some V) {c s : Nat} (o : ok V c) (h1 : first V c ≤ s) (h2 : s < first V c + V.per) : (Fat.after D V c = 0 → ¬Busy D s) ∧ (Fat.after D V c ≠ 0 → ¬Free D s) := by
  refine ⟨fun a ⟨W, d, e, od, b, q1, q2⟩ => ?_, fun a ⟨W, d, e, od, b, q1, q2⟩ => ?_⟩ <;> (rw [hV] at e; injection e with e; subst e; have := F.apart o od h1 h2 q1 q2; subst this; exact absurd a (by simp [b]))
section
variable (F : Fits n D V) (hV : vol (D 0) = some V)
include F hV
theorem table_low {E : Disk} (h0 : E 0 = D 0) {new : List (Nat × Nat)} (k : ∀ x ∈ new, x.1 < V.top) : ∀ w ∈ table E V new, ¬Busy D w.1 ∧ ¬Free D w.1 := by
  intro w m; unfold table at m; dsimp only at m; rw [h0] at m
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, List.any_eq_true, beq_iff_eq] at m
  obtain ⟨i, i1, y, ⟨t, ⟨-, x, x1, x2⟩, rfl⟩, rfl⟩ := m
  have a := k x x1; have b := F.top
  have t1 : t < le (D 0) 36 4 := by omega
  have t2 : (i + 1) * le (D 0) 36 4 ≤ le (D 0) 16 1 * le (D 0) 36 4 := Nat.mul_le_mul_right _ i1
  rw [Nat.add_mul, Nat.one_mul] at t2
  exact low_neither F hV (by dsimp only; omega)
theorem unknown_low : ∀ w ∈ unknown D V, ¬Busy D w.1 ∧ ¬Free D w.1 := by
  intro w m; unfold unknown at m; dsimp only at m; split at m
  · rename_i h; rw [List.mem_singleton.1 m]; exact low_neither F hV (by dsimp only; omega)
  · simp at m
theorem content_quiet {cs : List Nat} (h : ∀ c ∈ cs, ok V c ∧ Fat.after D V c = 0) (data : List UInt8) : Quiet D (content V cs data) := by
  intro w m; obtain ⟨s, b⟩ := w; unfold content at m
  have m1 := (List.of_mem_zip m).1
  simp only [List.mem_flatMap, List.mem_range'_1] at m1; obtain ⟨c, c1, c2, c3⟩ := m1
  exact (busy_not_free F hV (h c c1).1 c2 c3).1 (h c c1).2
theorem prepare_quiet {cs : List Nat} (h : ∀ c ∈ cs, ok V c ∧ Fat.after D V c = 0) (data : List UInt8) : Quiet D (content V cs data ++ table D V (links cs) ++ unknown D V) :=
  ((content_quiet F hV h data).append fun w m => (table_low F hV rfl (links_lt _ fun c m => (h c m).1.2) w m).1).append fun w m => (unknown_low F hV w m).1
omit F hV in
theorem spare_quiet {k : Nat} : ∀ c ∈ spare D V k, ok V c ∧ Fat.after D V c = 0 := fun _ m => ⟨spare_ok m, spare_free m⟩
/-- blocks in use, each once, and then the table -/
theorem once_then {l r : List Nat} (d : l.Nodup) (hl : ∀ s ∈ l, ¬Free D s) (hr : ∀ s ∈ r, ¬Busy D s ∧ ¬Free D s) : (l ++ r).Pairwise (Before D) :=
  List.pairwise_append.2 ⟨List.Pairwise.imp_of_mem (fun {a b} _ mb ne _ => ⟨hl b mb, fun _ => ne⟩) d, List.pairwise_of_forall_mem_list fun a m b _ q => absurd q (hr a m).1, fun a _ b m _ => ⟨(hr b m).2, fun q => absurd q (hr b m).1⟩⟩
theorem slot_kept {dir : List Nat} (hd : ∀ c ∈ dir, ok V c ∧ Fat.after D V c ≠ 0) {s : Slot} (m : s ∈ slots D V dir) : ¬Free D s.sector := by
  unfold slots at m; simp only [List.mem_flatMap, List.mem_range'_1, List.mem_map] at m
  obtain ⟨c, c1, t, ⟨t1, t2⟩, ⟨e, i⟩, _, rfl⟩ := m
  exact (busy_not_free F hV (hd c c1).1 t1 t2).2 (hd c c1).2
/-! ## The operations -/
theorem swap_calm {s old data gs} (hs : ¬Free D s.sector) (ho : ∀ c ∈ old, ok V c) (h : swap D V s old data = .ok gs) : (blocks gs).Pairwise (Before D) := by
  unfold swap at h; dsimp only at h; split at h
  · cases h
  simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  have q := prepare_quiet F hV (spare_quiet (k := clusters V data.length)) data
  have g1 := ((content_good F (fun c => spare_ok (D := D) (V := V) (k := clusters V data.length)) data).append (table_good F F.full rfl (links_lt _ (spare_lt (D := D) (V := V) (k := clusters V data.length))))).append (unknown_good F)
  unfold blocks; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; rw [List.map_append]
  refine quiet_first (fun a m => by obtain ⟨w, m', rfl⟩ := List.mem_map.1 m; exact q w m') ?_
  rw [List.map_append]; refine once_then F hV (by simp) (by simpa using hs) fun a m => ?_
  obtain ⟨w, m', rfl⟩ := List.mem_map.1 m
  exact table_low F hV (carry_zero g1) (by simp only [List.mem_map]; rintro x ⟨c, m, rfl⟩; exact (ho c m).2) w m'
theorem enter_calm {dir a e new data gs} (hd : ∀ c ∈ dir, ok V c ∧ Fat.after D V c ≠ 0) (he : e.length = 32) (hn : ∀ c ∈ new, ok V c ∧ Fat.after D V c = 0) (h : enter D V dir a e new data = .ok gs) : (blocks gs).Pairwise (Before D) := by
  have L := fun s => slot_kept F hV hd (s := s)
  have P : ∀ {g : Writes} {l : Writes}, Quiet D g → (l.map (·.1)).Nodup → (∀ s ∈ l.map (·.1), ¬Free D s) → ((g ++ l).map (·.1)).Pairwise (Before D) := fun {g l} q d f => by
    rw [List.map_append]; refine quiet_first (fun a m => by obtain ⟨w, m', rfl⟩ := List.mem_map.1 m; exact q w m') ?_
    have := once_then F hV (r := []) d f (by simp); rwa [List.append_nil] at this
  have N := prepare_quiet F hV hn data
  unfold enter at h; dsimp only at h; unfold blocks; split at h
  · rename_i s q hr
    obtain ⟨m1, m2⟩ := room_mem hr; have S := L s m1
    split at h
    · split at h
      · rename_i t; have T := L t (m2 t rfl)
        split at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; exact P N (by simp) (by simpa using S)
        · rename_i ne; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; rw [List.append_assoc]; split
          · exact P N (by simp) (by simpa using S)
          · exact P N (by simpa using ne) (by simpa using ⟨T, S⟩)
      · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; exact P N (by simp) (by simpa using S)
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; exact P N (by simp) (by simpa using S)
  · split at h
    · cases h
    · split at h
      · rename_i g new' last hl
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        have G := hn g (by simp); have N' : ∀ c ∈ new', ok V c ∧ Fat.after D V c = 0 := fun c m => hn c (by simp [m])
        have lk : ∀ x ∈ links [g] ++ links new', x.1 < V.top := fun x m => by
          rcases List.mem_append.1 m with m | m
          · exact links_lt [g] (by simpa using G.1.2) x m
          · exact links_lt _ (fun c m => (N' c m).1.2) x m
        have one : Good n ((List.range' (first V g) V.per).map fun s => (s, if s = first V g then patch (List.replicate 512 0) 0 e else List.replicate 512 (0 : UInt8))) := by
          intro w m; simp only [List.mem_map, List.mem_range'_1] at m; obtain ⟨s, ⟨a, b⟩, rfl⟩ := m
          obtain ⟨p, q⟩ := F.cluster G.1 a b
          refine ⟨p, q, ?_⟩; dsimp only; split
          · rw [patch_len (by simp [he])]; simp
          · simp
        have g1 := ((one.append (content_good F (fun c m => (N' c m).1) data)).append (table_good F F.full rfl lk)).append (unknown_good F)
        have q1 : Quiet D ((List.range' (first V g) V.per).map fun s => (s, if s = first V g then patch (List.replicate 512 0) 0 e else List.replicate 512 (0 : UInt8))) := by
          intro w m; simp only [List.mem_map, List.mem_range'_1] at m; obtain ⟨s, ⟨a, b⟩, rfl⟩ := m
          exact (busy_not_free F hV G.1 a b).1 G.2
        have q := ((q1.append (content_quiet F hV N' data)).append fun w m => (table_low F hV rfl lk w m).1).append fun w m => (unknown_low F hV w m).1
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; rw [List.map_append]
        refine quiet_first (fun a m => by obtain ⟨w, m', rfl⟩ := List.mem_map.1 m; exact q w m') (once_then F hV (l := []) (by simp) (by simp) fun a m => ?_)
        obtain ⟨w, m', rfl⟩ := List.mem_map.1 m
        exact table_low F hV (carry_zero g1) (by simp only [List.mem_singleton]; rintro x rfl; exact (hd last (List.mem_of_getLast? hl)).1.2) w m'
      · cases h
theorem make_calm {dir a mark size k data gs} (hd : ∀ c ∈ dir, ok V c ∧ Fat.after D V c ≠ 0) (ha : a.length = 11) (h : make D V dir a mark size k data = .ok gs) : (blocks gs).Pairwise (Before D) := by
  unfold make at h; dsimp only at h
  generalize (room a (slots D V dir)).isNone = w at h
  cases w <;> simp only [if_true, if_false, Bool.false_eq_true] at h <;> split at h
  · cases h
  · exact enter_calm F hV hd (fresh_len ha _ _ _) spare_quiet h
  · cases h
  · exact enter_calm F hV hd (fresh_len ha _ _ _) spare_quiet h
/-- an entry and its pieces -/
theorem without_calm {dir s i a new} (hd : ∀ c ∈ dir, ok V c ∧ Fat.after D V c ≠ 0) (hs : ¬Free D s.sector) :
    ((without D s (pieces a (slots D V dir) i) new).1.map (·.1) ++ (without D s (pieces a (slots D V dir) i) new).2.map (·.1)).Nodup ∧
    ∀ x ∈ (without D s (pieces a (slots D V dir) i) new).1.map (·.1) ++ (without D s (pieces a (slots D V dir) i) new).2.map (·.1), ¬Free D x := by
  unfold without; dsimp only; simp only [List.map_cons, List.map_nil, List.map_map, List.singleton_append]
  have e : ∀ (f : Nat → List UInt8) (l : List Nat), l.map ((fun w : Nat × List UInt8 => w.1) ∘ fun n => (n, f n)) = l := fun f l => by
    rw [show ((fun w : Nat × List UInt8 => w.1) ∘ fun n => (n, f n)) = id from rfl, List.map_id]
  rw [e]; refine ⟨List.nodup_cons.2 ⟨by simp, (once_each _).filter _⟩, fun x m => ?_⟩
  rcases List.mem_cons.1 m with rfl | m
  · exact hs
  · simp only [List.mem_filter, List.mem_eraseDups, List.mem_map] at m; obtain ⟨⟨p, m', rfl⟩, _⟩ := m
    exact slot_kept F hV hd (pieces_mem m')
theorem remove_calm {dir s i a old} (hd : ∀ c ∈ dir, ok V c ∧ Fat.after D V c ≠ 0) (hs : ¬Free D s.sector) (ho : ∀ c ∈ old, ok V c) : (blocks (remove D V s (pieces a (slots D V dir) i) old)).Pairwise (Before D) := by
  obtain ⟨d, f⟩ := without_calm F hV (i := i) (a := a) (new := [0xE5]) hd hs
  unfold remove blocks; dsimp only; generalize without D s (pieces a (slots D V dir) i) [0xE5] = w at d f ⊢; obtain ⟨w, more⟩ := w
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append] at d f ⊢
  refine quiet_first (fun a m => by obtain ⟨w, m', rfl⟩ := List.mem_map.1 m; exact (unknown_low F hV w m').1) ?_
  have T : ∀ s ∈ (table D V (old.map (·, 0))).map (·.1), ¬Busy D s ∧ ¬Free D s := fun a m => by
    obtain ⟨w, m', rfl⟩ := List.mem_map.1 m; exact table_low F hV rfl (by simp only [List.mem_map]; rintro x ⟨c, m, rfl⟩; exact (ho c m).2) w m'
  obtain ⟨p1, p2, p3⟩ := List.pairwise_append.1 (once_then F hV (r := []) d f (by simp) |> fun h => by rwa [List.append_nil] at h)
  refine List.pairwise_append.2 ⟨p1, quiet_first (fun a m => (T a m).1) p2, fun a m b m' => ?_⟩
  rcases List.mem_append.1 m' with m' | m'
  · exact fun _ => ⟨(T b m').2, fun q => absurd q (T b m').1⟩
  · exact p3 a m b m'
theorem longer_calm {s old more gs} (hs : ¬Free D s.sector) (ho : own D V s.e = some old) (far : ∀ c ∈ old, ¬(first V c ≤ s.sector ∧ s.sector < first V c + V.per)) (h : longer D V s old more = .ok gs) : (blocks gs).Pairwise (Before D) := by
  unfold longer at h; dsimp only at h; split at h
  · cases h
  split at h
  · exact swap_calm F hV hs (own_ok ho) h
  rename_i c; cases h; unfold blocks; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; split
  · simp
  rename_i ne
  generalize hd : (old.flatMap (Fat.bytes D V)).take (le s.e 28 4) ++ more = data at c ⊢
  have pos : 0 < data.length := by rw [← hd, List.length_append]; have := List.length_pos_iff.2 ne; omega
  have pp := F.per; have hk := own_full F ho; generalize le s.e 28 4 / 512 = k at hk ⊢
  have hc : clusters V data.length = old.length := by simpa using c
  have c1 : data.length ≤ old.length * (V.per * 512) := by
    have := Nat.div_add_mod (data.length + V.per * 512 - 1) (V.per * 512); have m := Nat.mod_lt (data.length + V.per * 512 - 1) (show 0 < V.per * 512 by omega)
    unfold clusters at hc; rw [hc, Nat.mul_comm] at this; omega
  have on : old ≠ [] := by rintro rfl; rw [List.length_nil, Nat.zero_mul] at c1; omega
  have len : 0 < old.length := List.length_pos_iff.2 on
  have lm : old.getLastD 0 ∈ old := by rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast on]; exact List.getLast_mem on
  have c2 : (data.length + 511) / 512 ≤ old.length * V.per := by rw [← Nat.mul_assoc] at c1; omega
  have c3 : old.length * V.per = (old.length - 1) * V.per + V.per := by
    conv => lhs; rw [show old.length = old.length - 1 + 1 by omega, Nat.add_mul, Nat.one_mul]
  rw [List.map_append, List.map_fst_zip (by rw [sectors_length, List.length_range']; exact Nat.le_refl _)]
  have q : ∀ x ∈ List.range' (first V (old.getLastD 0) + (k - (old.length - 1) * V.per)) ((data.length + 511) / 512 - k), first V (old.getLastD 0) ≤ x ∧ x < first V (old.getLastD 0) + V.per := fun x m => by
    rw [List.mem_range'_1] at m; omega
  have := once_then F hV (l := List.range' (first V (old.getLastD 0) + (k - (old.length - 1) * V.per)) ((data.length + 511) / 512 - k) ++ [s.sector]) (r := [])
    (List.nodup_append.2 ⟨List.nodup_range' .., by simp, fun a m b m' e => by rw [List.mem_singleton.1 m'] at e; subst e; exact far _ lm (q _ m)⟩)
    (fun x m => by
      rcases List.mem_append.1 m with m | m
      · exact (busy_not_free F hV (own_ok ho _ lm) (q x m).1 (q x m).2).2 (own_busy ho _ lm)
      · rw [List.mem_singleton.1 m]; exact hs) (by simp)
  simpa using this
end
/-- **the orders of `change`** -/
theorem change_calm {op : Op} {os : List Order} (hD : Full D) (h : change n D op = .ok os) : (written os).Pairwise (Before D) := by
  obtain ⟨V, w, gs, _, hV, ht, hs, _, hw, hg, rfl⟩ := change_ok h
  clear h; have h := hg; clear hg
  rw [written_orders]
  obtain ⟨pe, fp, ⟨l, H⟩, fd⟩ := seek_here hD hV ht hs hw
  have fa : fineB w.a = true := fp _ (by rw [pe]; simp)
  have da := fine_dots fa; have al := fine_len fa; have F := H.fits
  have hd : ∀ c ∈ w.dir, ok V c ∧ Fat.after D V c ≠ 0 := fun c m => H.busy c (H.mine_sub m)
  rcases fd with ⟨fn, em⟩ | ⟨s, i, fs, em⟩
  · unfold writes at h; rw [fn] at h
    cases op <;> dsimp only at h
    case write => exact make_calm F hV hd al h
    case mkdir => exact make_calm F hV hd al h
    case append => split at h; exact make_calm F hV hd al h; cases h
    all_goals cases h
  · have sm : (s, i) ∈ named D V w.dir w.a := by rw [em]; simp
    obtain ⟨X, Y, Wf, _, se⟩ := named_found sm
    have pl := H.place Wf.at_p
    obtain ⟨⟨c, c1, c2, c3⟩, _⟩ := places_mem.1 Wf.at_p
    have sf : ¬Free D s.sector := (busy_not_free F hV (hd c c1).1 c2 c3).2 (hd c c1).2
    unfold writes at h; rw [fs] at h
    cases op with
    | read p => cases h
    | mkdir p => cases h
    | rename p q =>
      dsimp only at h; unfold renamed at h; split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      injection h with h; subst h
      obtain ⟨d, f⟩ := without_calm F hV (i := i) (a := w.a) (new := q.getLastD []) hd sf
      have := once_then F hV (r := []) d f (by simp); rw [List.append_nil] at this
      unfold blocks; rw [List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append]; exact this
    | rmdir p =>
      dsimp only at h; split at h
      · unfold emptied at h; split at h
        · rename_i e2; split at h
          · cases h
          · injection h with h; subst h; exact remove_calm F hV hd sf (run_ok _ _ _ e2)
        · cases h
      · cases h
    | delete p =>
      dsimp only at h; split at h
      · cases h
      split at h
      · cases h
      rename_i ho; injection h with h; subst h; exact remove_calm F hV hd sf (own_ok ho)
    | write p data =>
      dsimp only at h; split at h
      · cases h
      split at h
      · cases h
      rename_i ho; exact swap_calm F hV sf (own_ok ho) h
    | append p more =>
      dsimp only at h; split at h
      · cases h
      split at h
      · cases h
      rename_i old ho
      exact longer_calm F hV sf ho (fun c m => pl.2.2.2.2 c (own_ok ho c m) ((H.old Wf da (se ▸ ho)).2.2 c m)) h
end Files
