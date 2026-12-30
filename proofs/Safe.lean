-- SPDX-License-Identifier: GPL-2.0-only
import Created
/-! # Wherever it stops: the old tree or the new one (`safe`), on a sound disk (`goes_on`). For all six operations and every disk whose sectors have 512 bytes. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
theorem carry_orders : ∀ (gs : List Writes) (D : Disk), done D (orders gs) = gs.foldl carry D
  | [], _ => rfl
  | g :: gs, D => by
    by_cases q : g = []
    · subst q; exact carry_orders gs D
    · have : orders (g :: gs) = g.map (fun (s, b) => .write s b) ++ .flush :: orders gs := by unfold orders; rw [List.filter_cons_of_pos (by simpa using q)]; simp
      rw [this, done_append, List.foldl_cons, ← carry_orders gs]; rfl
/-- what `change` went through before it wrote -/
theorem change_ok {n : Nat} {D : Disk} {op : Op} {os : List Order} (h : change n D op = .ok os) :
    ∃ V w gs, early op = none ∧ vol (D 0) = some V ∧ V.top ≤ 65536 ∧ sound n D V = true ∧ op.typed = true ∧ seek D V op.path = .ok w ∧ writes D V op w = .ok gs ∧ os = orders gs := by
  unfold change at h; split at h
  · cases h
  · rename_i ea; split at h
    · cases h
    · rename_i V hV; split at h
      · cases h
      · rename_i wd; split at h
        · cases h
        · rename_i sn; split at h
          · cases h
          · rename_i ty; split at h
            · cases h
            · rename_i w hw; split at h
              · cases h
              · rename_i gs hg; injection h with h
                exact ⟨V, w, gs, ea, hV, by unfold wide at wd; omega, by simpa using sn, by simpa using ty, hw, hg, h.symm⟩
section
variable {n : Nat} {D : Disk} {V : Vol}
/-- the directory that `seek` found, and the name in it -/
theorem seek_here (full : Full D) (hV : vol (D 0) = some V) (ht : V.top ≤ 65536) (hs : sound n D V = true) {p : Path} {w : Spot} (h : seek D V p = .ok w) :
    p = p.dropLast ++ [w.a] ∧ (∀ a ∈ p, fineB a = true) ∧ (∃ l, Here n D V p.dropLast w.up w.dir l) ∧ ((w.found = none ∧ named D V w.dir w.a = []) ∨ ∃ s i, w.found = some (s, i) ∧ named D V w.dir w.a = [(s, i)]) := by
  unfold seek at h; split at h
  · cases h
  · rename_i q; simp only [not_or, Bool.not_eq_false, List.all_eq_true] at q; obtain ⟨ne, fp⟩ := q
    have pe : p = p.dropLast ++ [p.getLastD []] := by rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne]; exact (List.dropLast_concat_getLast ne).symm
    have fd : ∀ a ∈ p.dropLast, a ∉ dots := fun a m => fine_dots (fp a ((List.dropLast_sublist p).subset m))
    split at h
    · cases h
    · rename_i c hc; split at h
      · cases h
      · rename_i dir hd
        obtain ⟨k, l, K, s⟩ := sound_kin hs
        have H : Here n D V p.dropLast c dir l := ⟨full, hV, hs, ht, ⟨k, K⟩, s, go_way _ fd hc, hd, fd⟩
        split at h
        · rename_i e; injection h with h; subst h; exact ⟨pe, fp, ⟨l, H⟩, .inl ⟨rfl, e⟩⟩
        · rename_i x e; injection h with h; subst h; exact ⟨pe, fp, ⟨l, H⟩, .inr ⟨x.1, x.2, rfl, e⟩⟩
        · cases h
theorem named_empty {b : Name} (hb : b ∉ dots) {dir : List Nat} (h1 : ¬ 2 ≤ (named D V dir b).length) (h2 : ¬ (named D V dir b).length = 1) : those b ((ends D V dir).filter counts) = [] :=
  named_free hb (List.length_eq_zero_iff.1 (by omega))
/-- **The groups of each operation are safe** -/
theorem writes_safe (full : Full D) (hV : vol (D 0) = some V) (ht : V.top ≤ 65536) (hs : sound n D V = true) {op : Op} (ea : early op = none) (ty : op.typed = true) {w : Spot} (hw : seek D V op.path = .ok w) {gs : List Writes} (h : writes D V op w = .ok gs) :
    Safe n D V gs (op.after (tree D)) := by
  obtain ⟨pe, fp, ⟨l, H⟩, fd⟩ := seek_here full hV ht hs hw
  have fa : fineB w.a = true := fp _ (by rw [pe]; simp)
  have da := fine_dots fa
  rcases fd with ⟨fn, em⟩ | ⟨s, i, fs, em⟩
  · -- a new name
    have free := named_free (D := D) (V := V) da em
    unfold writes at h; rw [fn] at h
    cases op with
    | read p => cases h
    | write p data =>
      dsimp only at h; change p = p.dropLast ++ [w.a] at pe
      have z : data.length < 2 ^ 32 := by unfold early at ea; dsimp only at ea; split at ea <;> simp at ea; rename_i q; unfold most at q; omega
      have := H.make fa free (by decide) z (N := some (.file data)) (fun cs c1 c2 c3 => ⟨file_prepared H.fits ht fa c2 c3 c1 z, by rw [c1]; exact clusters_enough H.fits.per _⟩) h
      change Safe n D V gs (put (tree D) p (some (.file data))); rw [pe]; exact this
    | mkdir p =>
      dsimp only at h; change p = p.dropLast ++ [w.a] at pe
      have := H.make fa free (by decide) (by decide) (N := some .dir) (fun cs c1 c2 c3 => by
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 c1
        refine ⟨dir_prepared H.fits ht fa (c3 c (by simp)) _, ?_⟩
        have := H.fits.per; rw [List.length_append, fresh_len (by decide), fresh_len (by decide)]; simp; omega) h
      change Safe n D V gs (put (tree D) p (some .dir)); rw [pe]; exact this
    | append p m =>
      cases m with
      | cons => cases h
      | nil =>
        dsimp only at h; rw [if_pos rfl] at h; change p = p.dropLast ++ [w.a] at pe
        have := H.make fa free (by decide) (by decide) (N := some (.file [])) (fun cs c1 c2 c3 => ⟨file_prepared H.fits ht fa c2 c3 c1 (by decide), by rw [c1]; exact clusters_enough H.fits.per _⟩) h
        have T : tree D p = none := by have := H.tree_name da free []; change tree D (p.dropLast ++ [w.a]) = _ at this; rw [pe, this]; simp
        unfold Op.after; dsimp only; rw [T]; dsimp only; rw [if_pos rfl, pe]; exact this
    | delete p => cases h
    | rename p q => cases h
    | rmdir p => cases h
  · -- a name that is there
    obtain ⟨X, Y, W, Xi, se⟩ := named_found (show (s, i) ∈ named D V w.dir w.a by rw [em]; simp)
    have U := named_alone (D := D) (V := V) da em; rw [se] at U
    have pf : Fore D X (pieces w.a (slots D V w.dir) i) := pieces_rows W.places Xi
    -- what is at the name
    have at1 : tree D (op.path.dropLast ++ [w.a]) = if isDir s.e then some .dir else some (.file (body D V s.e)) := by
      rw [H.tree_name da U, ← se]; simp [look]
    have gone : ∀ old, ¬ isDir s.e → own D V s.e = some old → Safe n D V (remove D V s (pieces w.a (slots D V w.dir) i) old) (put (tree D) (op.path.dropLast ++ [w.a]) none) := fun old nd ho => by
      refine H.remove W da U pf (fO := [old]) (kO := []) (lO := []) (by rw [← se]; simp [ho]) ?_ (by simp) fun b r => ?_
      · rw [← se]; unfold subs; rw [List.filter_cons_of_neg (by simpa using nd)]; exact .nil
      · rw [H.tree_name da U, ← se]; simp [nd]
    unfold writes at h; rw [fs] at h
    cases op with
    | read p => cases h
    | write p data =>
      dsimp only at h; change p = p.dropLast ++ [w.a] at pe
      have z : data.length < 2 ^ 32 := by unfold early at ea; dsimp only at ea; split at ea <;> simp at ea; rename_i q; unfold most at q; omega
      split at h
      · cases h
      · rename_i nd; split at h
        · cases h
        · rename_i old ho; have := H.swap se W da U nd ho z h
          change Safe n D V gs (put (tree D) p (some (.file data))); rw [pe]; exact this
    | append p m =>
      dsimp only at h; change p = p.dropLast ++ [w.a] at pe
      split at h
      · cases h
      · rename_i nd; split at h
        · cases h
        · rename_i old ho; have := H.longer se W da U nd ho h
          change tree D (p.dropLast ++ [w.a]) = _ at at1; rw [← pe, if_neg nd] at at1
          unfold Op.after; dsimp only; rw [at1]; dsimp only; rw [pe]; exact this
    | delete p =>
      dsimp only at h; change p = p.dropLast ++ [w.a] at pe
      split at h
      · cases h
      · rename_i nd; split at h
        · cases h
        · rename_i old ho; injection h with h; subst h
          change Safe n D V _ (put (tree D) p none); rw [pe]; exact gone old nd ho
    | rename p q =>
      dsimp only at h; change p = p.dropLast ++ [w.a] at pe
      have eq : q = p.dropLast ++ [q.getLastD []] := by
        unfold early at ea; dsimp only at ea; split at ea
        · cases ea
        · rename_i k; simp only [not_or, Decidable.not_not] at k; obtain ⟨k1, _, k3⟩ := k
          rw [k1, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast k3]; exact (List.dropLast_concat_getLast k3).symm
      unfold renamed at h; split at h
      · cases h
      · rename_i fb; have fb : fineB (q.getLastD []) = true := by simpa using fb
        split at h
        · cases h
        · rename_i n2; split at h
          · cases h
          · rename_i n1; injection h with h; subst h
            have := H.rename W da U pf fb (named_empty (fine_dots fb) n2 n1)
            have e2 : Op.rename p q = Op.rename (p.dropLast ++ [w.a]) (p.dropLast ++ [q.getLastD []]) := by rw [← pe, ← eq]
            rw [e2]; exact this
    | mkdir p => cases h
    | rmdir p =>
      dsimp only at h; change p = p.dropLast ++ [w.a] at pe
      split at h
      · rename_i dd; unfold emptied at h; split at h
        · rename_i es old h1 h2; split at h
          · cases h
          · rename_i ev; injection h with h; subst h
            have ne : es.filter counts = [] := by
              rw [List.filter_eq_nil_iff]; intro e m k; apply ev; exact List.any_eq_true.2 ⟨e, m, by unfold counts at k; exact k⟩
            have cl : subs [row D (s.sector, s.at')] = [cluster s.e] := by rw [← se]; unfold subs; rw [List.filter_cons_of_pos (by simpa using dd)]; rfl
            change Safe n D V _ (put (tree D) p none); rw [pe]
            refine H.remove W da U pf (fO := [[]]) (by rw [← se]; simp [own, dd]) (by rw [cl]; exact Kin.cons (files := []) h2 h1 (by rw [ne]; rfl) (by rw [ne]; exact .nil) .nil) (by simp) fun b r => ?_
            rw [H.tree_name da U, ← se]; simp only [if_pos dd, look_cons h1, ne]; simp [those]
        · cases h
      · cases h
end
theorem halts_zero {n : Nat} {D' : Disk} : ∀ {gs : List Writes}, Groups n gs → ∀ D, Halts D gs D' → D' 0 = D 0
  | [], _, _, h => by rw [show D' = _ from h]
  | g :: gs, G, D, h => by
    have g0 := G g (by simp)
    rcases h with h | h
    · exact (h 0).resolve_right fun m => absurd (g0 _ m).1 (by simp)
    · rw [halts_zero (fun x m => G x (by simp [m])) _ h, carry_zero g0]
/-- **(2) Wherever the orders stop, the reader gives the old tree or the new one.** Any of the writes since the last flush may be there, others not. -/
theorem safe (n : Nat) (D : Disk) (op : Op) (os : List Order) (D' : Disk) (hD : ∀ i, (D i).length = 512) (h : change n D op = .ok os) (s : Stop D os D') : tree D' = tree D ∨ tree D' = op.after (tree D) := by
  obtain ⟨V, w, gs, ea, hV, ht, hs, ty, hw, hg, rfl⟩ := change_ok h
  exact ((writes_safe hD hV ht hs ea ty hw hg).1 D' (stop_orders _ _ _ s)).1
/-- **(2b) and the disk is sound**, so the next operation can begin there -/
theorem goes_on (n : Nat) (D : Disk) (op : Op) (os : List Order) (D' : Disk) (hD : ∀ i, (D i).length = 512) (h : change n D op = .ok os) (s : Stop D os D') : Sound n D' := by
  obtain ⟨V, w, gs, ea, hV, ht, hs, ty, hw, hg, rfl⟩ := change_ok h
  have H := stop_orders _ _ _ s
  have z := halts_zero (writes_good (Fits.of hD hV hs) (seek_good hw) hg) D H
  exact sound_iff.2 ⟨V, by rw [z]; exact hV, ((writes_safe hD hV ht hs ea ty hw hg).1 D' H).2⟩
/-- the second half of (1): **after all orders the tree is the new one** -/
theorem done_after (n : Nat) (D : Disk) (op : Op) (os : List Order) (hD : ∀ i, (D i).length = 512) (h : change n D op = .ok os) : tree (done D os) = op.after (tree D) := by
  obtain ⟨V, w, gs, ea, hV, ht, hs, ty, hw, hg, rfl⟩ := change_ok h
  rw [carry_orders]; exact (writes_safe hD hV ht hs ea ty hw hg).2
/-! ## The last order is a flush -/
theorem orders_flush {gs : List Writes} (h : ∃ g ∈ gs, g ≠ []) : ∃ t, orders gs = t ++ [.flush] := by
  unfold orders; generalize hf : gs.filter (· ≠ []) = fs
  have ne : fs ≠ [] := by obtain ⟨g, g1, g2⟩ := h; rw [← hf]; exact List.ne_nil_of_mem (List.mem_filter.2 ⟨g1, by simpa using g2⟩)
  rw [← List.dropLast_concat_getLast ne, List.flatMap_append, List.flatMap_singleton]; exact ⟨_, (List.append_assoc _ _ _).symm⟩
theorem writes_some {n : Nat} {D : Disk} {V : Vol} (F : Fits n D V) {op : Op} {w : Spot} (W : Sought n D V w) {gs : List Writes} (h : writes D V op w = .ok gs) : ∃ g ∈ gs, g ≠ [] := by
  have sw : ∀ {s old data gs}, swap D V s old data = .ok gs → ∃ g ∈ gs, g ≠ [] := fun {s old data gs} h => by
    unfold swap at h; dsimp only at h; split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
  have en : ∀ {a e new data gs}, e.length = 32 → (∀ c ∈ new, ok V c) → enter D V w.dir a e new data = .ok gs → ∃ g ∈ gs, g ≠ [] := fun {a e new data gs} el nk h => by
    have G := enter_good F W.dir el nk h
    unfold enter at h; dsimp only at h; split at h
    · split at h
      · split at h
        · split at h <;> (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩)
        · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
      · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
    · split at h
      · cases h
      · split at h
        · rename_i g new last hl; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          have lo := W.dir last (List.mem_of_getLast? hl)
          obtain ⟨b, hb⟩ := table_has F (E := _) (carry_zero (G _ List.mem_cons_self)) (new := [(last, g)]) (x := (last, g)) (by simp) lo.2
          exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, List.ne_nil_of_mem hb⟩
        · cases h
  have mk : ∀ {a mark size k data gs}, a.length = 11 → make D V w.dir a mark size k data = .ok gs → ∃ g ∈ gs, g ≠ [] := fun {a mark size k data gs} al h => by
    unfold make at h; dsimp only at h; generalize (room a (slots D V w.dir)).isNone = m at h
    cases m <;> simp only [if_true, if_false, Bool.false_eq_true] at h <;> split at h
    · cases h
    · exact en (fresh_len al _ _ _) (fun _ m => spare_ok m) h
    · cases h
    · exact en (fresh_len al _ _ _) (fun _ m => spare_ok m) h
  have rm : ∀ s ps old, ∃ g ∈ remove D V s ps old, g ≠ [] := fun s ps old => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
  unfold writes at h; split at h
  · cases h
  · exact mk W.a h
  · split at h; exact mk W.a h; cases h
  · exact mk W.a h
  · unfold renamed at h; split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · injection h with h; subst h; exact ⟨_, List.mem_cons_self, by simp⟩
  · split at h
    · unfold emptied at h; split at h
      · split at h
        · cases h
        · injection h with h; subst h; exact rm _ _ _
      · cases h
    · cases h
  · cases h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · exact sw h
        · unfold longer at h; dsimp only at h; split at h
          · cases h
          · split at h
            · exact sw h
            · injection h with h; subst h; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
        · injection h with h; subst h; exact rm _ _ _
/-- **When the library says that it is done, it is on the disk**: the last order is a flush. -/
theorem settled (n : Nat) (D : Disk) (op : Op) (os : List Order) (hD : ∀ i, (D i).length = 512) (h : change n D op = .ok os) : ∃ t, os = t ++ [.flush] := by
  obtain ⟨V, w, gs, ea, hV, ht, hs, ty, hw, hg, rfl⟩ := change_ok h
  have F := Fits.of hD hV hs; exact orders_flush (writes_some F (seek_good hw) hg)
/-! ## The assumptions can be met: the small disk of Inside.lean, with a stop at each place -/
theorem tiny_safe : ∃ os, change 6 tiny (.write [[65, 32, 32, 32, 32, 32, 32, 32, 84, 88, 84]] [66]) = .ok os ∧ os ≠ [] ∧ (∀ D', Stop tiny os D' → Sound 6 D') ∧ Stop tiny os (done tiny os) := by
  have w := tiny_works; split at w
  · rename_i os h; refine ⟨os, h, fun e => by subst e; simp at w, fun D' s => goes_on 6 tiny _ os D' tiny_full h s, ?_⟩
    have := done_stop os [] tiny; rwa [List.append_nil] at this
  · cases w
end Files
