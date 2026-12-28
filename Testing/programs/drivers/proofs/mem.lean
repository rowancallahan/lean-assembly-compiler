/-! ## What free memory is -/
/-- `n` bytes from place `i`, the low one first, as a number -/
def le (l : List UInt8) (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (l.getD i 0).toNat + 256 * le l (i + 1) n
/-- the entries of a memory map, `d` bytes each -/
def entries (d : Nat) (map : List UInt8) : List (List UInt8) := (List.range (map.length / d)).map fun i => map.drop (i * d)
def kind (e : List UInt8) : Nat := le e 0 4
/-- the entry covers page `p`: its address / 4096, and its number of pages -/
def covers (e : List UInt8) (p : Nat) : Prop := le e 8 8 / 4096 ≤ p ∧ p < le e 8 8 / 4096 + le e 24 8
/-- free: a usable entry (type 7) covers it, and no entry of another type -/
def free (d : Nat) (map : List UInt8) (p : Nat) : Prop := (∃ e ∈ entries d map, covers e p ∧ kind e = 7) ∧ ∀ e ∈ entries d map, covers e p → kind e = 7
def be8 (a : Nat) : List UInt8 := [.ofNat (a / 2 ^ 56), .ofNat (a / 2 ^ 48), .ofNat (a / 2 ^ 40), .ofNat (a / 2 ^ 32), .ofNat (a / 2 ^ 24), .ofNat (a / 2 ^ 16), .ofNat (a / 2 ^ 8), .ofNat a]
/-- how a list of ranges is written -/
def write (r : List (Nat × Nat)) : List UInt8 := r.flatMap fun a => be8 a.1 ++ be8 a.2

/-! ## Numbers -/
theorem ad (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add]; omega
theorem lt' (a b : UInt64) : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
theorem eq' (a b : UInt64) : (a == b) = decide (a.toNat = b.toNat) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, UInt64.toNat_inj]
theorem le_lt (l : List UInt8) (n : Nat) : ∀ i, le l i n < 256 ^ n := by
  induction n with
  | zero => intro i; simp [le]
  | succ n ih => intro i; have := ih (i + 1); have := (l.getD i 0).toNat_lt; rw [le, Nat.pow_succ]; omega
theorem le_drop (l : List UInt8) (k n : Nat) : ∀ i, le (l.drop k) i n = le l (k + i) n := by
  induction n with
  | zero => intro i; rfl
  | succ n ih => intro i; rw [le, le, ih, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]; rfl
theorem rd_nat (x : List UInt8) (p : UInt64) : (rd x p).toNat = (x.getD p.toNat 0).toNat := by rw [rd, UInt8.toNat_toUInt64]
theorem l2_nat (x : List UInt8) (p : UInt64) (h : p.toNat < 2 ^ 60) : (l2 x p).toNat = le x p.toNat 2 := by
  have h0 := (x.getD p.toNat 0).toNat_lt; have h1 := (x.getD (p.toNat + 1) 0).toNat_lt
  simp only [l2, UInt64.toNat_add, UInt64.toNat_mul, rd_nat, UInt64.reduceToNat, le, show (p.toNat + 1) % 2 ^ 64 = p.toNat + 1 by omega]; omega
theorem l4_nat (x : List UInt8) (p : UInt64) (h : p.toNat < 2 ^ 59) : (l4 x p).toNat = le x p.toNat 4 := by
  have e := ad p 2 (by simp; omega); simp only [UInt64.reduceToNat] at e
  have h0 := le_lt x 2 p.toNat; have h1 := le_lt x 2 (p.toNat + 2)
  simp only [l4, UInt64.toNat_add (l2 x p), UInt64.toNat_mul, l2_nat x p (by omega), l2_nat x (p + 2) (by omega), e, UInt64.reduceToNat]
  simp only [le, Nat.add_assoc, Nat.reduceAdd] at *; omega
theorem l8_nat (x : List UInt8) (p : UInt64) (h : p.toNat < 2 ^ 58) : (l8 x p).toNat = le x p.toNat 8 := by
  have e := ad p 4 (by simp; omega); simp only [UInt64.reduceToNat] at e
  have h0 := le_lt x 4 p.toNat; have h1 := le_lt x 4 (p.toNat + 4)
  simp only [l8, UInt64.toNat_add (l4 x p), UInt64.toNat_mul, l4_nat x p (by omega), l4_nat x (p + 4) (by omega), e, UInt64.reduceToNat]
  simp only [le, Nat.add_assoc, Nat.reduceAdd] at *; omega
theorem p8_eq (x o : List UInt8) (a : UInt64) : p8 x o a = o ++ be8 a.toNat := by
  have k : ∀ s : UInt64, s.toNat < 64 → (a >>> s).toUInt8 = UInt8.ofNat (a.toNat / 2 ^ s.toNat) := fun s hs => by
    apply UInt8.toNat_inj.1; rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']
  have k0 : a.toUInt8 = UInt8.ofNat a.toNat := by apply UInt8.toNat_inj.1; simp
  simp only [p8, put, be8, List.append_assoc, List.cons_append, List.nil_append, k0]
  rw [k 56 (by decide), k 48 (by decide), k 40 (by decide), k 32 (by decide), k 24 (by decide), k 16 (by decide), k 8 (by decide)]; rfl

/-! ## The entries, as the program sees them -/
def first (e : List UInt8) : Nat := le e 8 8 / 4096
def last (e : List UInt8) : Nat := min (first e + le e 24 8) (2 ^ 52)
def spots (E : List (List UInt8)) : List Nat := E.flatMap fun e => [first e, last e]
theorem first_lt (e : List UInt8) : first e < 2 ^ 52 := by have := le_lt e 8 8; unfold first; omega
theorem covers_iff (e : List UInt8) (p : Nat) (h : p < 2 ^ 52) : covers e p ↔ first e ≤ p ∧ p < last e := by unfold covers last first; omega
theorem spots_le (E : List (List UInt8)) : ∀ b ∈ spots E, b ≤ 2 ^ 52 := by
  intro b hb; obtain ⟨e, -, he⟩ := List.mem_flatMap.1 hb; have h := first_lt e
  rcases List.mem_cons.1 he with h' | h'
  · omega
  · have := List.mem_singleton.1 h'; unfold last at this; omega
section
variable (x : List UInt8) (hx : x.length < 2 ^ 32) (d : UInt64) (hd : 32 ≤ d.toNat) (hd2 : d.toNat < 2 ^ 16)
include hx hd hd2 in
theorem seen (p : UInt64) (hp : p.toNat + d.toNat ≤ x.length) : (lo x p).toNat = first (x.drop p.toNat) ∧ (hi x p).toNat = last (x.drop p.toNat) ∧ (l4 x p).toNat = kind (x.drop p.toNat) := by
  have e8 := ad p 8 (by simp; omega); have e24 := ad p 24 (by simp; omega); simp only [UInt64.reduceToNat] at e8 e24
  have a : (lo x p).toNat = first (x.drop p.toNat) := by rw [lo, UInt64.toNat_div, l8_nat _ _ (by omega), first, le_drop, e8]; rfl
  have b : (l8 x (p + 24)).toNat = le (x.drop p.toNat) 24 8 := by rw [l8_nat _ _ (by omega), le_drop, e24]
  have f := first_lt (x.drop p.toNat)
  have s : (4503599627370496 - lo x p).toNat = 2 ^ 52 - first (x.drop p.toNat) := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [a]; simp; omega)), a]; rfl
  refine ⟨a, ?_, by rw [l4_nat _ _ (by omega), kind, le_drop]; rfl⟩
  unfold hi last; split
  · rename_i h; rw [lt', b, s] at h; rw [ad _ _ (by rw [a, b]; omega), a, b]; omega
  · rename_i h; rw [lt', b, s] at h; simp only [UInt64.reduceToNat]; omega
/-- `r` is the smallest of `a` and the numbers of `B` above `c` -/
def Least (c a : Nat) (B : List Nat) (r : Nat) : Prop := (r = a ∨ r ∈ B ∧ c < r) ∧ r ≤ a ∧ ∀ b ∈ B, c < b → r ≤ b
theorem Least.append {c a r s : Nat} {B C : List Nat} (h : Least c a B r) (k : Least c r C s) : Least c a (B ++ C) s := by
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨k1, k2, k3⟩ := k
  refine ⟨?_, by omega, fun b hb hc => ?_⟩
  · rcases k1 with rfl | k1
    · rcases h1 with h1 | h1
      · exact .inl h1
      · exact .inr ⟨by simp [h1.1], h1.2⟩
    · exact .inr ⟨by simp [k1.1], k1.2⟩
  · rcases List.mem_append.1 hb with q | q
    · have := h3 b q hc; omega
    · exact k3 b q hc
theorem mi_eq (c a b : UInt64) : Least c.toNat a.toNat [b.toNat] (mi c a b).toNat := by
  unfold mi Least; by_cases h : c.toNat < b.toNat
  · rw [if_pos ((lt' _ _).2 h)]; by_cases k : b.toNat < a.toNat
    · rw [if_pos ((lt' _ _).2 k)]; exact ⟨.inr ⟨by simp, h⟩, by omega, by simp⟩
    · rw [if_neg (fun q => k ((lt' _ _).1 q))]; exact ⟨.inl rfl, Nat.le_refl _, by simp; omega⟩
  · rw [if_neg (fun q => h ((lt' _ _).1 q))]; exact ⟨.inl rfl, Nat.le_refl _, by simp; omega⟩
/-- the entries from place `p` on -/
def from' (d p : Nat) : List (List UInt8) := (List.range ((x.length - p) / d)).map fun i => x.drop (p + i * d)
include hd hx in
theorem from_step (p : Nat) (hp : p ≤ x.length) : from' x d.toNat p = if p + d.toNat ≤ x.length then x.drop p :: from' x d.toNat (p + d.toNat) else [] := by
  unfold from'; split
  · rename_i h
    have : (x.length - p) / d.toNat = (x.length - (p + d.toNat)) / d.toNat + 1 := by rw [show x.length - p = (x.length - (p + d.toNat)) + d.toNat by omega, Nat.add_div_right _ (by omega)]
    rw [this, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_mul, Nat.add_zero]; congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, Nat.succ_mul]; congr 1; omega
  · rw [Nat.div_eq_of_lt (by omega)]; rfl
include hx hd hd2 in
theorem fits (p : UInt64) (hp : p.toNat ≤ x.length) : (p + d ≤ len x ↔ p.toNat + d.toNat ≤ x.length) ∧ (p + d).toNat = p.toNat + d.toNat := by
  have e := ad p d (by omega); exact ⟨by rw [UInt64.le_iff_toNat_le, e, len_nat x (by omega)], e⟩
include hx hd hd2 in
theorem nb_eq (c : UInt64) (n : Nat) : ∀ p a : UInt64, p.toNat ≤ x.length → x.length < p.toNat + n → Least c.toNat a.toNat (spots (from' x d.toNat p.toNat)) (nb n x d c p a).toNat := by
  induction n with
  | zero => intro p a h1 h2; omega
  | succ n ih =>
    intro p a h1 h2
    obtain ⟨f1, f2⟩ := fits x hx d hd hd2 p h1
    rw [nb, from_step x hx d hd _ h1]
    by_cases h : p.toNat + d.toNat ≤ x.length
    · rw [if_pos (f1.2 h), if_pos h]
      obtain ⟨s1, s2, -⟩ := seen x hx d hd hd2 p h
      have := ih (p + d) (mi c (mi c a (lo x p)) (hi x p)) (by omega) (by omega)
      rw [f2] at this
      have a1 := mi_eq c a (lo x p); have a2 := mi_eq c (mi c a (lo x p)) (hi x p)
      rw [s1] at a1; rw [s2] at a2
      exact (a1.append a2).append this
    · rw [if_neg (fun k => h (f1.1 k)), if_neg h]; exact ⟨.inl rfl, Nat.le_refl _, by simp [spots]⟩
theorem ex (P : List UInt8 → Prop) (e : List UInt8) (R : List (List UInt8)) : (∃ a ∈ e :: R, P a) ↔ P e ∨ ∃ a ∈ R, P a := by simp
include hx hd hd2 in
theorem fr_eq (c : UInt64) (hc : c.toNat < 2 ^ 52) (n : Nat) : ∀ p u : UInt64, u = 0 ∨ u = 1 → p.toNat ≤ x.length → x.length < p.toNat + n →
    ((fr n x d c p u == 1) = true ↔ (u = 1 ∨ ∃ e ∈ from' x d.toNat p.toNat, covers e c.toNat ∧ kind e = 7) ∧ ∀ e ∈ from' x d.toNat p.toNat, covers e c.toNat → kind e = 7) := by
  induction n with
  | zero => intro p u _ h1 h2; omega
  | succ n ih =>
    intro p u hu h1 h2
    obtain ⟨f1, f2⟩ := fits x hx d hd hd2 p h1
    rw [fr, from_step x hx d hd _ h1]
    by_cases h : p.toNat + d.toNat ≤ x.length
    · rw [if_pos (f1.2 h), if_pos h]
      obtain ⟨s1, s2, s3⟩ := seen x hx d hd hd2 p h
      have cv := covers_iff (x.drop p.toNat) c.toNat hc; rw [← s1, ← s2, ← Nat.not_lt, ← lt', ← lt'] at cv
      have step := fun (u : UInt64) (hu : u = 0 ∨ u = 1) => ih (p + d) u hu (by omega) (by omega)
      rw [f2] at step
      rw [ex, List.forall_mem_cons]
      by_cases a : c < lo x p
      · have no : ¬ covers (x.drop p.toNat) c.toNat := fun k => (cv.1 k).1 a
        rw [if_pos a, step u hu]; simp only [no, false_and, false_implies, true_and, false_or]
      · rw [if_neg a]; by_cases b : c < hi x p
        · have yes : covers (x.drop p.toNat) c.toNat := cv.2 ⟨a, b⟩
          rw [if_pos b, show (l4 x p == 7) = decide (kind (x.drop p.toNat) = 7) by rw [eq', s3]; rfl]; by_cases k : kind (x.drop p.toNat) = 7
          · rw [if_pos (by simpa using k), step 1 (.inr rfl)]; simp only [yes, k, true_or, or_true, true_and, true_implies]
          · rw [if_neg (by simpa using k)]; simp only [yes, k, true_implies, false_and, and_false, iff_false]; decide
        · have no : ¬ covers (x.drop p.toNat) c.toNat := fun k => b (cv.1 k).2
          rw [if_neg b, step u hu]; simp only [no, false_and, false_implies, true_and, false_or]
    · rw [if_neg (fun k => h (f1.1 k)), if_neg h]; simp

/-! ## From place to place -/
theorem fewer (B : List Nat) (b c : Nat) (h : b ∈ B) (hc : c < b) : (B.filter (b < ·)).length < (B.filter (c < ·)).length := by
  induction B with
  | nil => simp at h
  | cons a t ih =>
    have mono : (t.filter (b < ·)).length ≤ (t.filter (c < ·)).length := by
      clear ih h; induction t with
      | nil => simp
      | cons e t ih => rw [List.filter_cons, List.filter_cons]; by_cases k : b < e <;> by_cases l : c < e <;> simp [k, l] <;> omega
    rw [List.filter_cons, List.filter_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp [hc]; omega
    · have := ih h; by_cases k : b < a <;> by_cases l : c < a <;> simp [k, l] <;> omega
def Free (E : List (List UInt8)) (p : Nat) : Prop := (∃ e ∈ E, covers e p ∧ kind e = 7) ∧ ∀ e ∈ E, covers e p → kind e = 7
/-- `r` is the answer for the pages below `c`, of which those from `s` on are still open -/
def Good (E : List (List UInt8)) (r : List (Nat × Nat)) (s c : Nat) : Prop :=
  s ≤ c ∧ c ≤ 2 ^ 52 ∧ r.Pairwise (fun a b => a.2 < b.1) ∧ (∀ a ∈ r, a.1 < a.2 ∧ a.2 < s) ∧ ∀ p < c, Free E p ↔ (∃ a ∈ r, a.1 ≤ p ∧ p < a.2) ∨ s ≤ p
theorem out_eq (s c : UInt64) (r : List (Nat × Nat)) (h : s.toNat ≤ c.toNat) : out x (write r) s c = write (if s.toNat < c.toNat then r ++ [(s.toNat, c.toNat)] else r) := by
  rw [out]; by_cases k : s.toNat < c.toNat
  · rw [if_pos ((lt' _ _).2 k), if_pos k, p8_eq, p8_eq]; simp [write]
  · rw [if_neg (fun q => k ((lt' _ _).1 q)), if_neg k]
/-- the open pages become a range -/
theorem Good.close {E : List (List UInt8)} {r : List (Nat × Nat)} {s c : Nat} (h : Good E r s c) (b : Nat) (hb : c < b) (hb2 : b ≤ 2 ^ 52) (no : ∀ p, c ≤ p → p < b → ¬ Free E p) :
    Good E (if s < c then r ++ [(s, c)] else r) b b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  by_cases k : s < c
  · rw [if_pos k]
    refine ⟨Nat.le_refl _, hb2, ?_, ?_, ?_⟩
    · rw [List.pairwise_append]; exact ⟨h3, by simp, fun a ha b hb => by simp at hb; subst hb; exact (h4 a ha).2⟩
    · intro a ha; rcases List.mem_append.1 ha with ha | ha
      · have := h4 a ha; omega
      · simp at ha; subst ha; exact ⟨k, hb⟩
    · intro p hp; by_cases q : p < c
      · rw [h5 p q]; simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨a, ha, h⟩ | h)
          · exact .inl ⟨a, .inl ha, h⟩
          · exact .inl ⟨_, .inr rfl, h, q⟩
        · rintro (⟨a, ha | rfl, h⟩ | h)
          · exact .inl ⟨a, ha, h⟩
          · exact .inr h.1
          · omega
      · refine ⟨fun f => absurd f (no p (by omega) hp), ?_⟩
        rintro (⟨a, ha, h⟩ | h)
        · rcases List.mem_append.1 ha with ha | ha
          · have := h4 a ha; omega
          · simp at ha; subst ha; dsimp only at h; omega
        · omega
  · rw [if_neg k]; have : s = c := by omega
    subst this
    refine ⟨Nat.le_refl _, hb2, h3, fun a ha => by have := h4 a ha; omega, fun p hp => ?_⟩
    by_cases q : p < s
    · rw [h5 p q]; exact or_congr Iff.rfl ⟨fun _ => by omega, fun _ => by omega⟩
    · refine ⟨fun f => absurd f (no p (by omega) hp), ?_⟩
      rintro (⟨a, ha, h⟩ | h)
      · have := h4 a ha; omega
      · omega
include hx hd hd2 in
theorem go_eq (h2x : 2 ≤ x.length) (n : Nat) : ∀ (s c : UInt64) (r : List (Nat × Nat)), Good (from' x d.toNat 2) r s.toNat c.toNat → ((spots (from' x d.toNat 2)).filter (c.toNat < ·)).length ≤ n →
    ∃ r', go n x d s c (write r) = write r' ∧ r'.Pairwise (fun a b => a.2 < b.1) ∧ (∀ a ∈ r', a.1 < a.2 ∧ a.2 ≤ 2 ^ 52) ∧ ∀ p < 2 ^ 52, Free (from' x d.toNat 2) p ↔ ∃ a ∈ r', a.1 ≤ p ∧ p < a.2 := by
  generalize hE : from' x d.toNat 2 = E
  have spot : ∀ e ∈ E, first e ∈ spots E ∧ last e ∈ spots E := fun e he => ⟨List.mem_flatMap.2 ⟨e, he, by simp⟩, List.mem_flatMap.2 ⟨e, he, by simp⟩⟩
  have done : ∀ (s c : UInt64) (r : List (Nat × Nat)), Good E r s.toNat c.toNat → (∀ b ∈ spots E, ¬ c.toNat < b) →
      ∃ r', out x (write r) s c = write r' ∧ r'.Pairwise (fun a b => a.2 < b.1) ∧ (∀ a ∈ r', a.1 < a.2 ∧ a.2 ≤ 2 ^ 52) ∧ ∀ p < 2 ^ 52, Free E p ↔ ∃ a ∈ r', a.1 ≤ p ∧ p < a.2 := by
    intro s c r hg hb
    have no : ∀ p, c.toNat ≤ p → p < 2 ^ 52 → ¬ Free E p := fun p h1 h2 ⟨⟨e, he, hc, _⟩, _⟩ => by
      have := (covers_iff e p h2).1 hc; have := hb _ (spot e he).2; omega
    refine ⟨_, out_eq x s c r hg.1, ?_⟩
    by_cases top : c.toNat < 2 ^ 52
    · obtain ⟨-, -, g3, g4, g5⟩ := hg.close (2 ^ 52) top (Nat.le_refl _) no
      exact ⟨g3, fun a ha => by have := g4 a ha; omega, fun p hp => by rw [g5 p hp]; exact ⟨fun h => h.resolve_right (by omega), .inl⟩⟩
    · obtain ⟨g1, g2, g3, g4, g5⟩ := hg
      have hc : c.toNat = 2 ^ 52 := by omega
      rw [hc] at g1 g5 ⊢
      by_cases k : s.toNat < 2 ^ 52
      · rw [if_pos k]
        refine ⟨?_, ?_, fun p hp => ?_⟩
        · rw [List.pairwise_append]; exact ⟨g3, by simp, fun a ha b hb => by simp at hb; subst hb; exact (g4 a ha).2⟩
        · intro a ha; rcases List.mem_append.1 ha with ha | ha
          · have := g4 a ha; omega
          · simp at ha; subst ha; exact ⟨k, Nat.le_refl _⟩
        · rw [g5 p hp]; simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro (⟨a, ha, h⟩ | h)
            · exact ⟨a, .inl ha, h⟩
            · exact ⟨_, .inr rfl, h, hp⟩
          · rintro ⟨a, ha | rfl, h⟩
            · exact .inl ⟨a, ha, h⟩
            · exact .inr h.1
      · rw [if_neg k]
        exact ⟨g3, fun a ha => by have := g4 a ha; omega, fun p hp => by rw [g5 p hp]; exact ⟨fun h => h.resolve_right (by omega), .inl⟩⟩
  induction n with
  | zero =>
    intro s c r hg hn; rw [go]
    exact done s c r hg fun b hb h => by have := List.length_pos_of_mem ((List.mem_filter (p := fun b => decide (c.toNat < b))).2 ⟨hb, by simpa using h⟩); omega
  | succ n ih =>
    intro s c r hg hn; rw [go]
    have L := nb_eq x hx d hd hd2 c (len' x) 2 0xFFFFFFFFFFFFFFFF (by simpa using h2x) (by simp [len'])
    simp only [UInt64.reduceToNat, hE] at L
    generalize nb (len' x) x d c 2 0xFFFFFFFFFFFFFFFF = b at L ⊢
    obtain ⟨L1, L2, L3⟩ := L
    have small := spots_le E
    by_cases hb : b.toNat = 0xFFFFFFFFFFFFFFFF
    · rw [if_pos (by rw [eq', hb]; rfl)]
      exact done s c r hg fun b' h h' => by have := L3 b' h h'; have := small b' h; omega
    · rw [if_neg (by rw [eq', decide_eq_true_iff]; exact hb)]
      obtain ⟨m1, m2⟩ := L1.resolve_left hb
      have b52 := small _ m1
      have same : ∀ p, c.toNat ≤ p → p < b.toNat → ∀ e ∈ E, covers e p ↔ covers e c.toNat := fun p h1 h2 e he => by
        rw [covers_iff e p (by omega), covers_iff e _ (by omega)]
        have q1 := L3 _ (spot e he).1; have q2 := L3 _ (spot e he).2; omega
      have sameF : ∀ p, c.toNat ≤ p → p < b.toNat → (Free E p ↔ Free E c.toNat) := fun p h1 h2 => by
        unfold Free
        exact and_congr ⟨fun ⟨e, he, h, k⟩ => ⟨e, he, (same p h1 h2 e he).1 h, k⟩, fun ⟨e, he, h, k⟩ => ⟨e, he, (same p h1 h2 e he).2 h, k⟩⟩
          ⟨fun h e he k => h e he ((same p h1 h2 e he).2 k), fun h e he k => h e he ((same p h1 h2 e he).1 k)⟩
      have F := fr_eq x hx d hd hd2 c (by omega) (len' x) 2 0 (.inl rfl) (by simpa using h2x) (by simp [len'])
      simp only [UInt64.reduceToNat, hE, show ((0 : UInt64) = 1) = False by simp, false_or] at F
      have cnt := fewer _ _ _ m1 m2
      by_cases f : (fr (len' x) x d c 2 0 == 1) = true
      · rw [if_pos f]
        obtain ⟨g1, g2, g3, g4, g5⟩ := hg
        refine ih s b r ⟨by omega, b52, g3, g4, fun p hp => ?_⟩ (by omega)
        by_cases q : p < c.toNat
        · exact g5 p q
        · exact ⟨fun _ => .inr (by omega), fun _ => (sameF p (by omega) hp).2 (F.1 f)⟩
      · rw [if_neg f, out_eq x s c r hg.1]
        exact ih b b _ (hg.close b.toNat m2 b52 fun p h1 h2 k => f (F.2 ((sameF p h1 h2).1 k))) (by omega)
end
/-- **The output is exactly the free memory:** ranges of pages, none empty, sorted, with a gap between any two (so they don't overlap, and none could be longer);
    a page below 2^52 (all there are) lies in one of them if and only if it is `free`. For every memory map, also with entries that overlap or run over the end. -/
theorem mem_free (d : UInt8) (d' : UInt8) (map : List UInt8) (hd : 32 ≤ d.toNat + 256 * d'.toNat) (hl : map.length < 2 ^ 31) :
    ∃ r : List (Nat × Nat), m (d :: d' :: map) = write r ∧ r.Pairwise (fun a b => a.2 < b.1) ∧ (∀ a ∈ r, a.1 < a.2 ∧ a.2 ≤ 2 ^ 52) ∧
      ∀ p < 2 ^ 52, (∃ a ∈ r, a.1 ≤ p ∧ p < a.2) ↔ free (d.toNat + 256 * d'.toNat) map p := by
  have e : (l2 (d :: d' :: map) 0).toNat = d.toNat + 256 * d'.toNat := by rw [l2_nat _ _ (by simp)]; simp [le]
  have a1 := d.toNat_lt; have a2 := d'.toNat_lt
  have en : from' (d :: d' :: map) (l2 (d :: d' :: map) 0).toNat 2 = entries (d.toNat + 256 * d'.toNat) map := by
    rw [e]; unfold from' entries; simp only [List.length_cons, Nat.add_sub_cancel]
    exact List.map_congr_left fun i _ => by rw [Nat.add_comm 2]; rfl
  have cnt : ∀ (E : List (List UInt8)), (spots E).length = 2 * E.length := by intro E; induction E with | nil => rfl | cons a t ih => rw [spots, List.flatMap_cons, List.length_append]; have : (t.flatMap fun e => [first e, last e]).length = 2 * t.length := ih; rw [this]; simp; omega
  have few : ((spots (entries (d.toNat + 256 * d'.toNat) map)).filter ((0 : UInt64).toNat < ·)).length ≤ len' (d :: d' :: map) := by
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    rw [cnt, entries, List.length_map, List.length_range]; simp only [len', List.length_cons]
    have := Nat.div_le_div_left (a := map.length) hd (by omega); omega
  obtain ⟨r, h1, h2, h3, h4⟩ := go_eq (d :: d' :: map) (by simp; omega) (l2 (d :: d' :: map) 0) (by omega) (by omega) (by simp) (len' (d :: d' :: map)) 0 0 []
    ⟨Nat.le_refl _, by simp, .nil, by simp, fun p h => absurd h (by simp)⟩ (by rw [en]; exact few)
  rw [en] at h4
  exact ⟨r, by rw [m, if_neg (by rw [lt', e]; simp; omega)]; exact h1, h2, h3, fun p hp => (h4 p hp).symm⟩
