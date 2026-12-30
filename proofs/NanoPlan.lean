-- SPDX-License-Identifier: GPL-2.0-only
import NanoModes
/-! # nano = Lean, 8: the two steps in the table, now and later -/
namespace Files
open Fat (At le Vol ok first)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {data : List UInt8}
/-- the words say: these numbers now, those later -/
structure Plan (V : Vol) (ws : Nat → Nat) (new late : List (Nat × Nat)) : Prop where
  keys : (new.map (·.1)).Nodup
  keys' : (late.map (·.1)).Nodup
  below : ∀ y ∈ new, y.1 < V.top ∧ y.2 < 2 ^ 28
  below' : ∀ y ∈ late, y.1 < V.top ∧ y.2 < 2 ^ 28
  apart : ∀ y ∈ new, ∀ z ∈ late, y.1 ≠ z.1
  now : ∀ c a, (c, a) ∈ new → ws c = 8 * a + 5
  later : ∀ c a, (c, a) ∈ late → (ws c = 4 ∧ a = 0) ∨ ws c = 8 * a + 6
  none' : ∀ c < V.top, (∀ a, (c, a) ∉ new) → (∀ a, (c, a) ∉ late) → ws c = 0
theorem newer_in {E : Disk} {new : List (Nat × Nat)} (s : (new.map (·.1)).Nodup) {c a : Nat} (m : (c, a) ∈ new) : newer E V new c = le (E (V.table + c / 128)) (c % 128 * 4) 4 / 2 ^ 28 * 2 ^ 28 + a := by
  have : new.find? (·.1 = c) = some (c, a) := by
    induction new with
    | nil => cases m
    | cons y l ih =>
      rw [List.map_cons, List.nodup_cons] at s; rcases List.mem_cons.1 m with e | m
      · subst e; simp
      · rw [List.find?_cons_of_neg (by simp only [decide_eq_true_eq]; intro e; exact s.1 (List.mem_map.2 ⟨_, m, e.symm⟩))]; exact ih s.2 m
  unfold newer; dsimp only; rw [this]
theorem newer_out {E : Disk} {new : List (Nat × Nat)} {c : Nat} (h : ∀ a, (c, a) ∉ new) : newer E V new c = le (E (V.table + c / 128)) (c % 128 * 4) 4 := by
  unfold newer; dsimp only; rw [List.find?_eq_none.2 fun y m => by simp only [decide_eq_true_eq]; rintro rfl; exact h _ m]
theorem Plan.small {ws new late} (P : Plan V ws new late) : ∀ c < V.top, ws c < 2 ^ 32 := by
  intro c hc; by_cases a : ∃ a, (c, a) ∈ new
  · obtain ⟨a, m⟩ := a; have := P.now c a m; have := (P.below _ m).2; omega
  · by_cases b : ∃ a, (c, a) ∈ late
    · obtain ⟨a, m⟩ := b; have := P.later c a m; have := (P.below' _ m).2; omega
    · rw [P.none' c hc (fun e m => a ⟨e, m⟩) fun e m => b ⟨e, m⟩]; decide
/-- step 1 -/
theorem Plan.first (W : View x n D V) {ws new late} (P : Plan V ws new late) {b : Buf} (B : Words x V b ws) : Fresh x D D V new b 1 := by
  refine fresh_of W B W.fits.full rfl P.keys P.below P.small (fun c hc => ?_) (fun _ _ _ => rfl) fun c hc => ?_
  · by_cases a : ∃ a, (c, a) ∈ new
    · refine iff_of_true (.inl ⟨?_, rfl⟩) a; obtain ⟨a, m⟩ := a; have := P.now c a m; omega
    · refine iff_of_false ?_ a; rintro (⟨h, _⟩ | ⟨h, _⟩)
      · by_cases b : ∃ a, (c, a) ∈ late
        · obtain ⟨a, m⟩ := b; have := P.later c a m; omega
        · rw [P.none' c hc (fun e m => a ⟨e, m⟩) fun e m => b ⟨e, m⟩] at h; cases h
      · cases h
  · intro v; by_cases a : ∃ a, (c, a) ∈ new
    · obtain ⟨a, m⟩ := a; have := P.now c a m; rw [newer_in P.keys m, if_pos (.inl (by omega)), show ws c / 8 = a by omega]
    · rw [newer_out fun e m => a ⟨e, m⟩]
      have h5 : ¬ (ws c % 8 = 5) := by
        by_cases b : ∃ a, (c, a) ∈ late
        · obtain ⟨a, m⟩ := b; have := P.later c a m; omega
        · rw [P.none' c hc (fun e m => a ⟨e, m⟩) fun e m => b ⟨e, m⟩]; decide
      rw [if_neg (by rintro (h | h); exact h5 h; exact absurd h.2 (by decide)), if_neg fun h => absurd h.2 (by decide)]
/-- a write that is not to the first table -/
def Aside (D : Disk) (V : Vol) (w : Nat × List UInt8) : Prop := w.1 < V.table ∨ V.table + le (D 0) 16 1 * le (D 0) 36 4 ≤ w.1
theorem turned_same {E : Disk} {new : List (Nat × Nat)} {t : Nat} (h : ∀ y ∈ new, y.1 / 128 ≠ t) : turned E V new t = E (V.table + t) := by
  unfold turned; rw [List.filter_eq_nil_iff.2 fun y m => by simpa using h y m]; rfl
theorem carry_turned (F : Fits n D V) {g : Writes} {new : List (Nat × Nat)} (k : ∀ y ∈ new, y.1 < V.top) (sub : table D V new ⊆ g) (h : ∀ w ∈ g, w ∈ table D V new ∨ Aside D V w) {t : Nat} (ht : t < le (D 0) 36 4) : carry D g (V.table + t) = turned D V new t := by
  have cp := Nat.pos_of_ne_zero F.copies
  have lg : le (D 0) 36 4 ≤ le (D 0) 16 1 * le (D 0) 36 4 := Nat.le_mul_of_pos_left _ cp
  have key : ∀ b, (V.table + t, b) ∈ g → b = turned D V new t ∧ ∃ y ∈ new, y.1 / 128 = t := fun b m => by
    rcases h _ m with m | m
    · rw [table_eq rfl] at m; simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, List.any_eq_true, beq_iff_eq, Prod.mk.injEq] at m
      obtain ⟨i, _, t', ⟨_, y, y1, y2⟩, e1, e2⟩ := m
      have tl : t' < le (D 0) 36 4 := by have := k y y1; have := F.top; omega
      have : i = 0 := by
        apply Classical.byContradiction; intro i0; have := Nat.le_mul_of_pos_left (le (D 0) 36 4) (Nat.pos_of_ne_zero i0); omega
      subst this; have : t' = t := by omega
      subst this; exact ⟨e2.symm, y, y1, y2⟩
    · unfold Aside at m; dsimp only at m; omega
  by_cases q : ∃ y ∈ new, y.1 / 128 = t
  · obtain ⟨y, y1, y2⟩ := q; obtain ⟨b, m⟩ := table_has F rfl y1 (k y y1); rw [y2] at m
    exact (key _ (carry_hit g D _ ⟨b, sub m⟩)).1
  · rw [turned_same fun y m e => q ⟨y, m, e⟩]; rcases carry_part D g (V.table + t) with e | m
    · exact e
    · exact absurd (key _ m).2 q
theorem carry_number (F : Fits n D V) {g : Writes} {new : List (Nat × Nat)} (s : (new.map (·.1)).Nodup) (k : ∀ y ∈ new, y.1 < V.top ∧ y.2 < 2 ^ 28) (sub : table D V new ⊆ g) (h : ∀ w ∈ g, w ∈ table D V new ∨ Aside D V w) {c : Nat} (hc : c < 128 * ((V.top + 127) / 128)) :
    le (carry D g (V.table + c / 128)) (c % 128 * 4) 4 = newer D V new c := by
  rw [carry_turned F (fun y m => (k y m).1) sub h (by have := F.top; omega), Nat.mul_comm _ 4, turned_num F.full (fun y m => (k y m).2) s _ _ (Nat.mod_lt _ (by decide)), show 128 * (c / 128) + c % 128 = c by omega]
/-- step 2: the disk is the one behind the first group `g` -/
theorem Plan.second (W : View x n D V) {ws new late} (P : Plan V ws new late) {b : Buf} (B : Words x V b ws) {g : Writes} (G : Good n g) (sub : table D V new ⊆ g) (h : ∀ w ∈ g, w ∈ table D V new ∨ Aside D V w) : Fresh x D (carry D g) V late b 2 := by
  have num := fun c hc => carry_number W.fits P.keys P.below sub h (c := c) hc
  refine fresh_of W B (carry_full W.fits.full G) (carry_zero G) P.keys' P.below' P.small (fun c hc => ?_) (fun c h1 h2 => ?_) fun c hc => ?_
  · by_cases a : ∃ a, (c, a) ∈ late
    · refine iff_of_true (.inr ⟨rfl, ?_⟩) a; obtain ⟨a, m⟩ := a; have := P.later c a m; omega
    · refine iff_of_false ?_ a; rintro (⟨_, h⟩ | ⟨_, h⟩)
      · cases h
      · by_cases b : ∃ a, (c, a) ∈ new
        · obtain ⟨a, m⟩ := b; have := P.now c a m; omega
        · rw [P.none' c hc (fun e m => b ⟨e, m⟩) fun e m => a ⟨e, m⟩] at h; omega
  · rw [num c h2, newer_out fun a m => by have := (P.below _ m).1; dsimp only at this; omega]
  · intro v; by_cases a : ∃ a, (c, a) ∈ late
    · obtain ⟨a, m⟩ := a; rw [newer_in P.keys' m, num c (by omega), newer_out fun a' m' => P.apart _ m' _ m rfl]
      rcases P.later c a m with ⟨h1, h2⟩ | h1
      · rw [h1, h2, if_neg (by decide), if_pos (by decide), Nat.add_zero]
      · rw [h1, if_pos (.inr ⟨by omega, rfl⟩), show (8 * a + 6) / 8 = a by omega]
    · rw [newer_out fun e m => a ⟨e, m⟩, num c (by omega)]
      by_cases b : ∃ a, (c, a) ∈ new
      · obtain ⟨a, m⟩ := b; have := P.now c a m; rw [newer_in P.keys m, if_pos (.inl (by omega)), show ws c / 8 = a by omega]
      · rw [newer_out fun e m => b ⟨e, m⟩, P.none' c hc (fun e m => b ⟨e, m⟩) fun e m => a ⟨e, m⟩, if_neg (by decide), if_neg (by decide)]
theorem content_aside (F : Fits n D V) (cs : List Nat) (full : List UInt8) : ∀ w ∈ content V cs full, Aside D V w := by
  intro w m; obtain ⟨s, b⟩ := w; have m1 := (List.of_mem_zip m).1; simp only [List.mem_flatMap, List.mem_range'_1] at m1
  obtain ⟨c, _, c2, _⟩ := m1; have := F.behind c; exact .inr (by dsimp only; omega)
theorem unknown_aside : ∀ w ∈ unknown D V, Aside D V w := by
  intro w m; unfold unknown at m; dsimp only at m; split at m
  · rename_i h; rw [List.mem_singleton.1 m]; exact .inl h.2.1
  · cases m
/-! ## Words of taken and old clusters -/
/-- the old chain becomes free later; the numbers 44 to 46 stay -/
theorem old_took (W : View x n D V) (k : Nat) : ∀ (l : List Nat) (c : UInt64) (b : Buf) (w : Nat → Nat) (p q r : Nat), Chained D V c.toNat l → l.length ≤ k → Took x V b w p q r →
    Took x V (Change.old k x (Change.tAB x) c b) (fun d => if d ∈ l then 4 else w d) p q r := by
  induction k with
  | zero =>
    intro l c b w p q r _ h B; cases l with
    | nil => simpa [Change.old] using B
    | cons _ _ => simp at h
  | succ k ih =>
    intro l c b w p q r h z B; unfold Change.old; cases l with
    | nil => rw [if_neg (by rw [Fat.lt']; have : 0x0FFFFFF8 ≤ c.toNat := h; simp only [UInt64.reduceToNat]; omega)]; simpa using B
    | cons d l =>
      obtain ⟨rfl, o, r'⟩ := h; have tp := W.top
      rw [if_pos (by rw [Fat.lt']; have := o.2; simp only [UInt64.reduceToNat]; omega)]
      rw [← W.nx o.2] at r'
      refine (ih l _ _ _ _ _ _ r' (by simpa using z) (B.set tp o.2 4)).same_words fun e _ => ?_
      by_cases q : e ∈ l
      · rw [if_pos q, if_pos (by simp [q])]
      · rw [if_neg q]; by_cases q' : e = c.toNat
        · rw [if_pos q', if_pos (by simp [q'])]; rfl
        · rw [if_neg q', if_neg (by simp [q, q'])]
theorem wl_in {l : List (Nat × Nat)} (s : (l.map (·.1)).Nodup) {c a : Nat} (m : (c, a) ∈ l) (w : Nat → Nat) : wl l w c = 8 * a + 5 := by
  have : l.find? (·.1 = c) = some (c, a) := by
    induction l with
    | nil => cases m
    | cons y l ih =>
      rw [List.map_cons, List.nodup_cons] at s; rcases List.mem_cons.1 m with e | m
      · subst e; simp
      · rw [List.find?_cons_of_neg (by simp only [decide_eq_true_eq]; intro e; exact s.1 (List.mem_map.2 ⟨_, m, e.symm⟩))]; exact ih s.2 m
  unfold wl; rw [this]
theorem wl_out {l : List (Nat × Nat)} {c : Nat} (h : ∀ a, (c, a) ∉ l) (w : Nat → Nat) : wl l w c = w c := by
  unfold wl; rw [List.find?_eq_none.2 fun y m => by simp only [decide_eq_true_eq]; rintro rfl; exact h _ m]
theorem key_mem {l : List (Nat × Nat)} {c : Nat} : (∃ a, (c, a) ∈ l) ↔ c ∈ l.map (·.1) := by
  constructor
  · rintro ⟨a, m⟩; exact List.mem_map.2 ⟨_, m, rfl⟩
  · intro m; obtain ⟨⟨_, a⟩, m', rfl⟩ := List.mem_map.1 m; exact ⟨a, m'⟩
/-- new clusters now, the old ones become free later -/
theorem plan_old {new : List (Nat × Nat)} {old : List Nat} (s : (new.map (·.1)).Nodup) (b : ∀ y ∈ new, y.1 < V.top ∧ y.2 < 2 ^ 28) (s' : old.Nodup) (b' : ∀ c ∈ old, c < V.top) (ap : ∀ y ∈ new, y.1 ∉ old) :
    Plan V (fun d => if d ∈ old then 4 else wl new (fun _ => 0) d) new (old.map (·, 0)) := by
  have mo : ∀ {y : Nat × Nat}, y ∈ old.map (·, 0) → y.1 ∈ old ∧ y.2 = 0 := fun m => by obtain ⟨c, m', rfl⟩ := List.mem_map.1 m; exact ⟨m', rfl⟩
  refine ⟨s, by rw [List.map_map]; simpa [Function.comp_def] using s', b, fun y m => ⟨b' _ (mo m).1, by rw [(mo m).2]; exact Nat.two_pow_pos 28⟩, fun y m z m' e => ap y m (e ▸ (mo m').1), fun c a m => ?_, fun c a m => ?_, fun c _ h h' => ?_⟩
  · rw [if_neg (ap _ m), wl_in s m]
  · obtain ⟨h1, h2⟩ := mo m; exact .inl ⟨if_pos h1, h2⟩
  · rw [if_neg fun m => h' 0 (List.mem_map.2 ⟨c, m, rfl⟩), wl_out h]
/-- the directory gets one cluster more: now the new ones, later the link from its last one -/
theorem plan_link {new : List (Nat × Nat)} {last g : Nat} (s : (new.map (·.1)).Nodup) (b : ∀ y ∈ new, y.1 < V.top ∧ y.2 < 2 ^ 28) (hl : last < V.top) (hg : g < 2 ^ 28) (ap : ∀ y ∈ new, y.1 ≠ last) :
    Plan V (fun d => if d = last then 8 * g + 6 else wl new (fun _ => 0) d) new [(last, g)] := by
  refine ⟨s, by simp, b, fun y m => by rw [List.mem_singleton.1 m]; exact ⟨hl, hg⟩, fun y m z m' => by rw [List.mem_singleton.1 m']; exact ap y m, fun c a m => ?_, fun c a m => ?_, fun c _ h h' => ?_⟩
  · rw [if_neg (ap _ m), wl_in s m]
  · injection List.mem_singleton.1 m with h1 h2; subst h1; subst h2; exact .inr (if_pos rfl)
  · rw [if_neg fun e => h' g (by rw [e]; simp), wl_out h]
end Files
