-- SPDX-License-Identifier: GPL-2.0-only
import NanoCame
/-! # nano = Lean, 25: after the whole directory: the name, and the place for a new one -/
namespace Files
open Fat (At le Vol ok first vol isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol}
theorem live_e0 (p : Nat × Nat) : live (row D p) = true ↔ e0 (slotOf D p) ≠ 0 := by unfold live e0 slotOf; simp
/-- the end was seen: what is behind it does not count -/
theorem Scan.more {a c P b} (H : Scan D a c P b) (h : nb b 33 = 1) (R) : Scan D a c (P ++ R) b := by
  rcases H with L | ⟨X, z, Y, e, O⟩
  · have := L.on.2; omega
  · cases Y with
    | nil => have := O.next.1 rfl; omega
    | cons q t => exact .inr ⟨X, z, q :: t ++ R, by rw [e]; simp, O.lives, O.zero, O.on, O.hits, O.rooms, by simp, fun q' t' e' => by injection e' with e' _; subst e'; exact O.next.2 q t rfl⟩
/-- the live places in front -/
theorem Scan.front {a c b mine} (H : Scan D a c (places V mine) b) : ∃ X Z, places V mine = X ++ Z ∧ (∀ p ∈ X, e0 (slotOf D p) ≠ 0) ∧ Hits D a c X b ∧ ends D V mine = X.map (row D) ∧ (Z = [] ∨ ∃ z Y, Z = z :: Y ∧ e0 (slotOf D z) = 0) := by
  have en : ∀ X Z, places V mine = X ++ Z → (∀ p ∈ X, e0 (slotOf D p) ≠ 0) → (Z = [] ∨ ∃ z Y, Z = z :: Y ∧ e0 (slotOf D z) = 0) → ends D V mine = X.map (row D) := fun X Z h lv hz => by
    unfold ends; rw [h, List.map_append, List.takeWhile_append_of_pos (fun r m => by obtain ⟨p, m', rfl⟩ := List.mem_map.1 m; exact (live_e0 p).2 (lv p m'))]
    rcases hz with e | ⟨z, Y, e, z0⟩
    · rw [e]; simp
    · rw [e, List.map_cons, List.takeWhile_cons_of_neg (fun q => (live_e0 z).1 q z0), List.append_nil]
  rcases H with L | ⟨X, z, Y, e, O⟩
  · exact ⟨_, [], (List.append_nil _).symm, L.lives, L.hits, en _ [] (List.append_nil _).symm L.lives (.inl rfl), .inl rfl⟩
  · exact ⟨X, z :: Y, e, O.lives, O.hits, en _ _ e O.lives (.inr ⟨z, Y, rfl, O.zero⟩), .inr ⟨z, Y, rfl, O.zero⟩⟩
theorem named_filter {X : List (Nat × Nat)} {mine : List Nat} (h : ends D V mine = X.map (row D)) (a : Name) : (named D V mine a).length = (X.filter (isA D a)).length := by rw [named_length, h, List.filter_map, List.length_map]; rfl
theorem Scan.often {a c b mine} (H : Scan D a c (places V mine) b) : nb b 18 = (named D V mine a).length ∧ nb b 55 = match c with | none => 0 | some c => (named D V mine c).length := by
  obtain ⟨X, Z, e, lv, h, en, _⟩ := H.front
  refine ⟨by rw [h.often, named_filter en], ?_⟩
  rw [h.other]; cases c with
  | none => rfl
  | some c => dsimp only; rw [named_filter en]; rfl
/-- **The entry with the name, if there is exactly one** -/
theorem Scan.one {a c b mine} (H : Scan D a c (places V mine) b) (h : nb b 18 = 1) : ∃ s X Y, named D V mine a = [(s, X.length)] ∧ s = slotOf D (s.sector, s.at') ∧ places V mine = X ++ (s.sector, s.at') :: Y ∧
    nb b 19 = s.sector ∧ nb b 20 = s.at' ∧ nb b 21 = cluster s.e ∧ nb b 22 = le s.e 28 4 ∧ nb b 23 = (s.e.getD 11 0).toNat ∧ nb b 49 = run' D a X ∧ ∀ h ≤ X.length, Spots X (s.sector, s.at') h (nb b 53) (nb b 54) := by
  have o := H.often.1; rw [h] at o
  obtain ⟨⟨s, i⟩, e⟩ := List.length_eq_one_iff.1 o.symm
  obtain ⟨X', Y', F, xi, se⟩ := named_found (D := D) (V := V) (mine := mine) (a := a) (s := s) (i := i) (by rw [e]; simp)
  obtain ⟨X, Z, e2, lv, h2, en, hz⟩ := H.front
  have sl : s = slotOf D (s.sector, s.at') := by cases s; simp only [slotOf] at se ⊢; rw [se]
  -- X' ++ p lies in X
  have cut : ∃ Y'', X = X' ++ (s.sector, s.at') :: Y'' := by
    have f := F.places; rw [e2] at f
    rcases List.append_eq_append_iff.1 f with ⟨Q, q1, q2⟩ | ⟨Q, q1, q2⟩
    · -- X' = X ++ Q
      exfalso; cases Q with
      | nil => rw [List.nil_append] at q2; rcases hz with hz | ⟨z, Y, hz, z0⟩
               · rw [hz] at q2; cases q2
               · rw [hz] at q2; injection q2 with q2 _; exact (live_e0 _).1 F.live (by rw [← q2]; exact z0)
      | cons r Q => rcases hz with hz | ⟨z, Y, hz, z0⟩
                    · rw [hz] at q2; cases q2
                    · rw [hz] at q2; injection q2 with q2 _
                      have := List.all_eq_true.1 F.before (row D r) (List.mem_map.2 ⟨r, by rw [q1]; simp, rfl⟩)
                      exact (live_e0 _).1 this (by rw [← q2]; exact z0)
    · cases Q with
      | nil => rw [List.nil_append] at q2; rcases hz with hz | ⟨z, Y, hz, z0⟩
               · rw [hz] at q2; cases q2
               · rw [hz] at q2; injection q2 with q2 _; exact absurd z0 ((live_e0 _).1 (by rw [← q2]; exact F.live))
      | cons r Q => rw [List.cons_append] at q2; injection q2 with q2 q3; exact ⟨Q, by rw [q1, q2]⟩
  obtain ⟨Y'', e3⟩ := cut
  have iA : isA D a (s.sector, s.at') = true := by unfold isA; exact decide_eq_true ⟨F.listed, F.name⟩
  have fl := h2.often; rw [h, e3, List.filter_append, List.filter_cons_of_pos iA, List.length_append, List.length_cons] at fl
  have L := h2.last X' _ Y'' e3 iA (List.eq_nil_of_length_eq_zero (by omega))
  rw [show row D (s.sector, s.at') = s.e from se.symm] at L
  subst xi; exact ⟨s, X', Y', e, sl, F.places, L⟩
theorem slots_map (V : Vol) (mine : List Nat) : slots D V mine = (places V mine).map (slotOf D) := slots_places D V mine
/-- what `Place` says, of a buffer -/
structure PlaceB (b : Buf) (D : Disk) (V : Vol) (dir : List Nat) (a : Name) : Prop where
  long : nb b 17 = if (room a (slots D V dir)).isNone then 1 else 0
  here : ∀ s q, room a (slots D V dir) = some (s, q) → (s.sector, s.at') = (nb b 19, nb b 20) ∧ nb b 20 < 16 ∧ (nb b 27 = 1 ↔ e0 s = 0) ∧
    (e0 s = 0 → match q with
      | some q => nb b 33 = 1 ∧ nb b 34 = q.sector ∧ nb b 35 = q.at' ∧ q.at' < 16 ∧ nb b 36 = (e0 q).toNat ∧ (q.sector = s.sector → q.at' ≠ s.at')
      | none => nb b 33 ≠ 1)
  full : room a (slots D V dir) = none → nb b 37 = (slots D V dir).length ∧ dir.getLast? = some (nb b 39)
/-- `pick` takes the place that Lean takes -/
theorem pick_choice {a : Name} {l : List Slot} {b : Buf} (len : 64 ≤ b.length) (R : Rooms a (cands l) b) (b17 : nb b 17 = 0) :
    (Change.pick b).length = b.length ∧ (∀ j, j ∉ [17, 19, 20, 27] → nb (Change.pick b) j = nb b j) ∧ (Small b → Small (Change.pick b)) ∧
    match choice a l with
    | none => nb (Change.pick b) 17 = 1
    | some (s, _) => nb (Change.pick b) 17 = 0 ∧ nb (Change.pick b) 19 = s.sector ∧ nb (Change.pick b) 20 = s.at' ∧ (nb (Change.pick b) 27 = 1 ↔ e0 s = 0) := by
  obtain ⟨⟨g1, g2⟩, a1, a2⟩ := R
  have one : ∀ s : Slot, (if e0 s = 0 then 1 else 0) = 1 ↔ e0 s = 0 := fun s => by split <;> simp_all
  unfold choice Change.pick; dsimp only
  cases hg : (cands l).filter (goodB a) with
  | cons c t =>
    obtain ⟨c1, c2, c3, c4⟩ := g2 c t hg
    rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact c1)]
    refine ⟨by simp only [set_len], fun j hj => ?_, fun S => (S.set _ (S.all 25 (by decide))).set _ (S.all 26 (by decide)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj; rw [nb_other _ (by simp; omega), nb_other _ (by simp; omega)]
    · rw [List.cons_append, List.head?_cons]; dsimp only; obtain ⟨s, q⟩ := c
      refine ⟨by simp [nbs, set_len, len, b17], by rw [← c2]; simp [nbs, set_len, len, bget_nb], by rw [← c3]; simp [nbs, set_len, len, bget_nb], ?_⟩
      rw [show nb (bset (bset b 19 (bget b 25)) 20 (bget b 26)) 27 = nb b 27 by simp [nbs, set_len, len], c4]; exact one s
  | nil =>
    rw [if_neg (by rw [beq_iff_eq, u64_nat]; have := g1 hg; rw [show (bget b 24).toNat = nb b 24 from rfl, this]; decide), List.nil_append]
    cases hc : cands l with
    | cons c t =>
      obtain ⟨c1, c2, c3, c4⟩ := a2 c t hc
      rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact c1)]
      refine ⟨by simp only [set_len], fun j hj => ?_, fun S => ((S.set _ (S.all 29 (by decide))).set _ (S.all 30 (by decide))).set _ (S.all 31 (by decide)), ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj; rw [nb_other _ (by simp; omega), nb_other _ (by simp; omega), nb_other _ (by simp; omega)]
      · rw [List.head?_cons]; dsimp only; obtain ⟨s, q⟩ := c
        refine ⟨by simp [nbs, set_len, len, b17], by rw [← c2]; simp [nbs, set_len, len, bget_nb], by rw [← c3]; simp [nbs, set_len, len, bget_nb], ?_⟩
        rw [show nb (bset (bset (bset b 19 (bget b 29)) 20 (bget b 30)) 27 (bget b 31)) 27 = nb b 31 by simp [nbs, set_len, len, bget_nb], c4]; exact one s
    | nil =>
      rw [if_neg (by rw [beq_iff_eq, u64_nat]; have := a1 hc; rw [show (bget b 28).toNat = nb b 28 from rfl, this]; decide)]
      refine ⟨set_len _ _ _, fun j hj => ?_, fun S => S.set _ (v := 1) (by decide), ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj; rw [nb_other _ (by simp; omega)]
      · rw [List.head?_nil]; dsimp only; simp [nbs, len]
theorem choice_mem {a : Name} {l : List Slot} {s q} (h : choice a l = some (s, q)) : s ∈ l := by
  have g : ∀ (l : List Slot) p, ∀ t ∈ pairs p l, t.1 ∈ l := by
    intro l; induction l with
    | nil => intro p t m; cases m
    | cons s l ih => intro p t m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simp
                     · simp [ih _ t m]
  have := List.mem_of_mem_head? (show (s, q) ∈ (((cands l).filter (goodB a)) ++ cands l).head? from h)
  unfold cands at this; simp only [List.mem_append, List.mem_filter] at this
  rcases this with m | m
  · exact g l none _ m.1.1
  · exact g l none _ m.1
/-- **The place for a new name** -/
theorem Scan.place {a c b mine} (F : Fits n D V) (nd : mine.Nodup) (o : ∀ c ∈ mine, ok V c) (len : 64 ≤ b.length) (H : Scan D a c (places V mine) b) (b17 : nb b 17 = 0) (h39 : nb b 33 ≠ 1 → mine.getLast? = some (nb b 39)) :
    PlaceB (Change.pick b) D V mine a ∧ (Change.pick b).length = b.length ∧ (∀ j, j ∉ [17, 19, 20, 27] → nb (Change.pick b) j = nb b j) ∧ (Small b → Small (Change.pick b)) := by
  have p16 : ∀ q ∈ places V mine, q.2 < 16 := fun q m => (places_mem.1 m).2
  rcases H with L | ⟨X, z, Y, e, O⟩
  · obtain ⟨l1, k, sm, c0⟩ := pick_choice len L.rooms b17
    have lv : ∀ s ∈ (places V mine).map (slotOf D), e0 s ≠ 0 := fun s m => by obtain ⟨p, m', rfl⟩ := List.mem_map.1 m; exact L.lives p m'
    obtain ⟨r1, r2⟩ := room_full a lv
    rw [← slots_map] at r1 r2 c0
    refine ⟨⟨?_, fun s q h => ?_, fun h => ?_⟩, l1, k, sm⟩
    · cases h : choice a (slots D V mine) with
      | none => rw [h] at c0; rw [r1.2 h]; exact c0
      | some t => rw [h] at c0; cases hr : room a (slots D V mine) with
        | none => rw [r1.1 hr] at h; cases h
        | some w => exact c0.1
    · obtain ⟨⟨p, h1⟩, h2⟩ := r2 s q h
      rw [h1] at c0; obtain ⟨_, c1, c2, c3⟩ := c0
      have m := choice_mem h1; rw [slots_map] at m; obtain ⟨t, m', rfl⟩ := List.mem_map.1 m
      exact ⟨by rw [c1, c2], by rw [c2]; exact p16 t m', c3, fun q => absurd q h2⟩
    · rw [k 37 (by decide), k 39 (by decide), L.count, slots_map, List.length_map]
      exact ⟨rfl, h39 (by rw [L.on.2]; decide)⟩
  · obtain ⟨l1, k, sm, c0⟩ := pick_choice len O.rooms b17
    have lv : ∀ s ∈ X.map (slotOf D), e0 s ≠ 0 := fun s m => by obtain ⟨p, m', rfl⟩ := List.mem_map.1 m; exact O.lives p m'
    obtain ⟨r1, r2⟩ := room_end a (Y := Y.map (slotOf D)) lv O.zero
    have sl : slots D V mine = X.map (slotOf D) ++ slotOf D z :: Y.map (slotOf D) := by rw [slots_map, e]; simp
    rw [← sl] at r1 r2
    have nn : choice a (X.map (slotOf D) ++ [slotOf D z]) ≠ none := by
      unfold choice; rw [cands_snoc, if_pos (by unfold freeB; simp [O.zero])]; simp
    refine ⟨⟨?_, fun s q h => ?_, fun h => absurd (r1.1 h) nn⟩, l1, k, sm⟩
    · obtain ⟨t, h⟩ := Option.ne_none_iff_exists'.1 nn
      rw [h] at c0; cases hr : room a (slots D V mine) with
      | none => exact absurd (r1.1 hr) nn
      | some w => exact c0.1
    · obtain ⟨⟨p, h1⟩, h2⟩ := r2 s q h
      rw [h1] at c0; obtain ⟨_, c1, c2, c3⟩ := c0
      have m := choice_mem h1
      have m' : ∃ t ∈ X ++ [z], s = slotOf D t := by
        rw [show X.map (slotOf D) ++ [slotOf D z] = (X ++ [z]).map (slotOf D) by simp] at m; obtain ⟨t, m', rfl⟩ := List.mem_map.1 m; exact ⟨t, m', rfl⟩
      obtain ⟨t, mt, rfl⟩ := m'
      refine ⟨by rw [c1, c2], by rw [c2]; exact p16 t (by rw [e]; rcases List.mem_append.1 mt with q | q; simp [q]; rw [List.mem_singleton.1 q]; simp), c3, fun z0 => ?_⟩
      have tz : t = z := by
        rcases List.mem_append.1 mt with q | q
        · exact absurd z0 (O.lives t q)
        · exact List.mem_singleton.1 q
      subst tz; rw [h2 z0]; cases Y with
      | nil => show nb _ 33 ≠ 1; rw [k 33 (by decide), O.next.1 rfl]; decide
      | cons y Y =>
        obtain ⟨o1, o2, o3, o4⟩ := O.next.2 y Y rfl
        show nb _ 33 = 1 ∧ nb _ 34 = y.1 ∧ nb _ 35 = y.2 ∧ y.2 < 16 ∧ nb _ 36 = _ ∧ (y.1 = t.1 → y.2 ≠ t.2); rw [k 33 (by decide), k 34 (by decide), k 35 (by decide), k 36 (by decide)]
        refine ⟨o1, o2, o3, p16 y (by rw [e]; simp), o4, fun q1 q2 => ?_⟩
        have nd2 := places_single F mine nd o; rw [e] at nd2
        have : y ≠ t := fun e => by rw [e] at nd2; simp [List.nodup_append] at nd2
        exact this (Prod.ext q1 q2)
end Files
