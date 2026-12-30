-- SPDX-License-Identifier: GPL-2.0-only
import NanoBoot
/-! # nano = Lean, 16: the marks for the clusters, and one entry -/
namespace Files
open Fat (At le Vol ok first vol isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol}
theorem Checked.fits (C : Checked n D V) (hD : Full D) : Fits n D V := by
  obtain ⟨hV, _, a, b, _, _⟩ := C
  unfold Fat.vol at hV; dsimp only at hV; split at hV
  case isFalse => simp at hV
  rename_i q; obtain ⟨-, -, -, -, p, d, c0⟩ := q
  unfold Fat.total at a
  have pp : 0 < le (D 0) 13 1 := by simp at p; omega
  injection hV with hV; subst hV; dsimp only at b ⊢
  refine ⟨hD, by dsimp only; omega, rfl, ?_, fun c h => ?_, by dsimp only; omega, pp, c0⟩
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  · obtain ⟨h1, h2⟩ := h; unfold first; dsimp only at h2 ⊢; replace h2 := Nat.lt_of_lt_of_le h2 (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
    have h3 : c - 2 + 1 ≤ (le (D 0) 32 4 - (le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4)) / le (D 0) 13 1 := by omega
    have h4 := (Nat.le_div_iff_mul_le pp).1 h3
    rw [Nat.add_mul, Nat.one_mul] at h4; omega
/-- the program has found something wrong -/
def Bad (b : Buf) : Prop := nb b 40 = 1 ∧ nb b 9 ≤ 65536 ∧ 64 ≤ b.length
/-- the marks of the clusters -/
structure Marks (V : Vol) (b : Buf) (M : Nat → Nat) : Prop where
  long : 64 + V.top ≤ b.length
  mark : ∀ c < V.top, nb b (64 + c) = M c
/-- only marks, and numbers from this list, are different -/
def Else (b b' : Buf) (l : List Nat) : Prop := b'.length = b.length ∧ ∀ i < 64, i ∉ l → nb b' i = nb b i
theorem Else.refl (b l) : Else b b l := ⟨rfl, fun _ _ _ => rfl⟩
theorem Else.trans {b b' b'' l} (a : Else b b' l) (c : Else b' b'' l) : Else b b'' l := ⟨c.1.trans a.1, fun i h m => (c.2 i h m).trans (a.2 i h m)⟩
theorem Else.more {b b' l l'} (a : Else b b' l) (h : l ⊆ l') : Else b b' l' := ⟨a.1, fun i hi m => a.2 i hi fun q => m (h q)⟩
theorem cell_nat (tp : V.top ≤ 65536) {c : UInt64} (h : c.toNat < V.top) : (64 + c).toNat = 64 + c.toNat := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
theorem Marks.set {b M} (K : Marks V b M) (tp : V.top ≤ 65536) {c : UInt64} (h : c.toNat < V.top) (v : UInt64) : Marks V (bset b (64 + c) v) (fun d => if d = c.toNat then v.toNat else M d) ∧ Else b (bset b (64 + c) v) [] := by
  have e := cell_nat tp h; have l := K.long
  refine ⟨⟨by rw [set_len]; exact l, fun d hd => ?_⟩, set_len _ _ _, fun i hi _ => by rw [nb_set _ _ _ _ (by omega), if_neg (by omega)]⟩
  rw [nb_set _ _ _ _ (by omega), e]; by_cases q : d = c.toNat
  · rw [if_pos (by omega), if_pos q]
  · rw [if_neg (by omega), if_neg q]; exact K.mark d hd
theorem Marks.num {b M} (K : Marks V b M) {i : UInt64} (h : i.toNat < 64) (v : UInt64) : Marks V (bset b i v) M ∧ Else b (bset b i v) [i.toNat] ∧ nb (bset b i v) i.toNat = v.toNat := by
  have l := K.long
  exact ⟨⟨by rw [set_len]; exact l, fun d hd => by rw [nb_set _ _ _ _ (by omega), if_neg (by omega)]; exact K.mark d hd⟩, ⟨set_len _ _ _, fun j _ m => by rw [nb_set _ _ _ _ (by omega), if_neg (by simpa using m)]⟩, by rw [nb_set _ _ _ _ (by omega), if_pos rfl]⟩
theorem Marks.get {b M} (K : Marks V b M) (tp : V.top ≤ 65536) {c : UInt64} (h : c.toNat < V.top) : (bget b (64 + c)).toNat = M c.toNat := by rw [bget_nb, cell_nat tp h]; exact K.mark _ h
theorem nb_other (b : Buf) {i : UInt64} {j : Nat} (h : j ≠ i.toNat) (v : UInt64) : nb (bset b i v) j = nb b j := by unfold bset nb; rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
theorem bad_bad {b : Buf} (l : 64 ≤ b.length) (tp : V.top ≤ 65536) (b9 : nb b 9 = V.top) : Bad (Change.bad b) := by
  unfold Bad Change.bad; rw [set_len, nb_other (j := 9) _ (by decide), nb_set _ _ _ _ (by simp only [UInt64.reduceToNat]; omega)]; exact ⟨rfl, by omega, l⟩
theorem Bad.set {b : Buf} (h : Bad b) {i : UInt64} (h1 : i.toNat ≠ 40) (h2 : i.toNat ≠ 9) (v : UInt64) : Bad (bset b i v) := ⟨by rw [nb_other _ (Ne.symm h1)]; exact h.1, by rw [nb_other _ (Ne.symm h2)]; exact h.2.1, by rw [set_len]; exact h.2.2⟩
theorem Bad.bad {b : Buf} (h : Bad b) : Bad (Change.bad b) := by
  unfold Change.bad; exact ⟨by rw [nb_set _ _ _ _ (by have := h.2.2; simp only [UInt64.reduceToNat]; omega)]; rfl, by rw [nb_other _ (by decide)]; exact h.2.1, by rw [set_len]; exact h.2.2⟩
theorem Bad.cell {b : Buf} (h : Bad b) {c : UInt64} (k : c < bget b 9) (v : UInt64) : Bad (bset b (64 + c) v) := by
  rw [Fat.lt', bget_nb] at k; have k : c.toNat < nb b 9 := k; have := h.2.1
  have e : (64 + c).toNat = 64 + c.toNat := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  exact h.set (by omega) (by omega) v
theorem Bad.file (m : Nat) : ∀ {b : Buf} (_ : Bad b) (x f c k), Bad (Change.file m x f c k b) := by
  induction m with
  | zero => intro b h x f c k; exact h.bad
  | succ m ih =>
    intro b h x f c k; unfold Change.file; split
    · split; exact h.bad; exact h
    · split
      · rename_i q; simp only [Bool.and_eq_true, decide_eq_true_eq] at q; exact ih (h.cell q.1.2 1) _ _ _ _
      · exact h.bad
theorem Bad.dir {b : Buf} (h : Bad b) (c) : Bad (Change.dir c b) := by
  unfold Change.dir; split
  · rename_i q; simp only [Bool.and_eq_true, decide_eq_true_eq] at q; split
    · exact (h.cell q.1.2 2).set (by decide) (by decide) c
    · exact h.cell q.1.2 2
  · exact h.bad
theorem Bad.entry {b : Buf} (h : Bad b) (x f p) : Bad (Change.entry x f p b) := by
  unfold Change.entry; split
  · exact h
  · split
    · exact h
    · split
      · exact h.dir _
      · split
        · split; exact h; exact h.bad
        · exact h.file _ _ _ _ _
theorem Bad.ents (m : Nat) : ∀ {b : Buf} (_ : Bad b) (x f p e), Bad (Change.ents m x f p e b) := by
  induction m with
  | zero => intro b h x f p e; exact h
  | succ m ih =>
    intro b h x f p e; unfold Change.ents; split
    · split; exact h.set (by decide) (by decide) 1; exact ih (h.entry _ _ _) _ _ _ _
    · exact h
theorem Bad.seen (m : Nat) : ∀ {b : Buf} (_ : Bad b) (x f i z), Bad (Change.seen m x f i z b) := by
  induction m with
  | zero => intro b h x f i z; exact h
  | succ m ih =>
    intro b h x f i z; unfold Change.seen; split
    · dsimp only; have c : Bad (if 0x7FFFFFFF < Change.l4 x (Change.bat x + 4 * i) then bset b 13 0 else b) := by split; exact h.set (by decide) (by decide) 0; exact h
      generalize (if 0x7FFFFFFF < Change.l4 x (Change.bat x + 4 * i) then bset b 13 0 else b) = b' at c ⊢
      split; exact ih c _ _ _ _; exact ih (c.ents _ _ _ _ _) _ _ _ _
    · exact h
/-- entries do not touch number 13 -/
def Low (b b' : Buf) : Prop := nb b' 13 = nb b 13 ∧ nb b' 9 = nb b 9
theorem Low.cell {b : Buf} (h : nb b 9 ≤ 65536) {c : UInt64} (k : c < bget b 9) (v : UInt64) : Low b (bset b (64 + c) v) := by
  rw [Fat.lt', bget_nb] at k; have k : c.toNat < nb b 9 := k
  have e : (64 + c).toNat = 64 + c.toNat := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  exact ⟨nb_other _ (by omega) v, nb_other _ (by omega) v⟩
theorem Low.trans {b b' b''} (a : Low b b') (c : Low b' b'') : Low b b'' := ⟨c.1.trans a.1, c.2.trans a.2⟩
theorem Low.bad (b : Buf) : Low b (Change.bad b) := ⟨nb_other _ (by decide) _, nb_other _ (by decide) _⟩
theorem Low.file (m : Nat) : ∀ {b : Buf} (_ : nb b 9 ≤ 65536) (x f c k), Low b (Change.file m x f c k b) := by
  induction m with
  | zero => intro b h x f c k; exact .bad b
  | succ m ih =>
    intro b h x f c k; unfold Change.file; split
    · split; exact .bad b; exact ⟨rfl, rfl⟩
    · split
      · rename_i q; simp only [Bool.and_eq_true, decide_eq_true_eq] at q; have l := Low.cell h q.1.2 1; exact l.trans (ih (by rw [l.2]; exact h) _ _ _ _)
      · exact .bad b
theorem entry_13 {b : Buf} (h : nb b 9 ≤ 65536) (x f p) : nb (Change.entry x f p b) 13 = nb b 13 := by
  have d : ∀ c, Low b (Change.dir c b) := fun c => by
    unfold Change.dir; split
    · rename_i q; simp only [Bool.and_eq_true, decide_eq_true_eq] at q; split
      · exact (Low.cell h q.1.2 2).trans ⟨nb_other _ (by decide) _, nb_other _ (by decide) _⟩
      · exact .cell h q.1.2 2
    · exact .bad b
  unfold Change.entry; split
  · rfl
  · split
    · rfl
    · split
      · exact (d _).1
      · split
        · split; rfl; exact (Low.bad b).1
        · exact (Low.file _ h _ _ _ _).1
/-- the clusters of a file, from `c` on: they were free of marks, and get one -/
theorem file_marks (W : View x n D V) (m : Nat) : ∀ (c k : UInt64) (b : Buf) (M : Nat → Nat), Marks V b M → nb b 9 = V.top → c.toNat < 2 ^ 32 →
    Bad (Change.file m x (Change.tAB x) c k b) ∨ ∃ cs, Fat.chain D V k.toNat c.toNat = some cs ∧ cs.Nodup ∧ (∀ c ∈ cs, ok V c ∧ M c = 0) ∧ Marks V (Change.file m x (Change.tAB x) c k b) (fun d => if d ∈ cs then 1 else M d) ∧ Else b (Change.file m x (Change.tAB x) c k b) [] := by
  have tp := W.top
  induction m with
  | zero => intro c k b M K _ _; exact .inl (bad_bad (by have := K.long; omega) tp (by assumption))
  | succ m ih =>
    intro c k b M K b9 c32; have bl : 64 ≤ b.length := by have := K.long; omega
    unfold Change.file; by_cases k0 : k.toNat = 0
    · rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact k0)]; by_cases e : c.toNat < 0x0FFFFFF8
      · rw [if_pos (by rw [Fat.lt']; exact e)]; exact .inl (bad_bad bl tp b9)
      · rw [if_neg (by rw [Fat.lt']; exact e)]
        exact .inr ⟨[], by rw [k0]; unfold Fat.chain; rw [if_pos (by omega)], List.nodup_nil, by simp, by simpa using K, .refl _ _⟩
    · rw [if_neg (by rw [beq_iff_eq, u64_nat]; exact k0)]
      by_cases q : (2 ≤ c.toNat ∧ c.toNat < V.top) ∧ M c.toNat = 0
      · rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, u64_nat]; exact ⟨⟨q.1.1, by rw [bget_nb]; exact b9 ▸ q.1.2⟩, by rw [K.get tp q.1.2]; exact q.2⟩)]
        obtain ⟨⟨c2, ct⟩, m0⟩ := q; obtain ⟨K1, E1⟩ := K.set tp ct 1
        have k1 : (k - 1).toNat = k.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega)]; rfl
        have nx := W.nx ct
        rcases ih (Change.nx x (Change.tAB x) c) (k - 1) _ _ K1 (by rw [E1.2 9 (by decide) (by simp)]; exact b9) (by rw [nx]; unfold Fat.after; omega) with h | ⟨cs, h1, h2, h3, h4, h5⟩
        · exact .inl h
        · rw [k1, nx] at h1
          have nc : c.toNat ∉ cs := fun m => by have := (h3 _ m).2; rw [if_pos rfl] at this; cases this
          refine .inr ⟨c.toNat :: cs, ?_, List.nodup_cons.2 ⟨nc, h2⟩, fun d m => ?_, ⟨h4.long, fun d hd => ?_⟩, E1.trans h5⟩
          · rw [show k.toNat = (k.toNat - 1) + 1 by omega]; unfold Fat.chain; rw [if_pos ⟨c2, ct⟩, h1]; rfl
          · rcases List.mem_cons.1 m with e | m
            · rw [e]; exact ⟨⟨c2, ct⟩, m0⟩
            · have := h3 d m; rw [if_neg (fun e : d = c.toNat => nc (e ▸ m))] at this; exact this
          · rw [h4.mark d hd]; by_cases e : d = c.toNat
            · subst e; rw [if_neg nc, if_pos rfl, if_pos (by simp)]; rfl
            · rw [if_neg e]; simp only [List.mem_cons, e, false_or]
      · rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, u64_nat]; rintro ⟨⟨a, a'⟩, a''⟩; rw [bget_nb] at a'; have a' : c.toNat < V.top := b9 ▸ a'; rw [K.get tp a'] at a''; exact q ⟨⟨a, a'⟩, a''⟩)]
        exact .inl (bad_bad bl tp b9)
/-- a directory begins at `c`: it is looked at later -/
theorem dir_marks (tp : V.top ≤ 65536) {c : UInt64} {b : Buf} {M : Nat → Nat} (K : Marks V b M) (b9 : nb b 9 = V.top) :
    Bad (Change.dir c b) ∨ (ok V c.toNat ∧ M c.toNat = 0 ∧ Marks V (Change.dir c b) (fun d => if d = c.toNat then 2 else M d) ∧ Else b (Change.dir c b) [43] ∧ nb (Change.dir c b) 43 = min (nb b 43) c.toNat) := by
  have bl : 64 ≤ b.length := by have := K.long; omega
  unfold Change.dir; by_cases q : (2 ≤ c.toNat ∧ c.toNat < V.top) ∧ M c.toNat = 0
  · rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, u64_nat]; exact ⟨⟨q.1.1, by rw [bget_nb]; exact b9 ▸ q.1.2⟩, by rw [K.get tp q.1.2]; exact q.2⟩)]
    obtain ⟨⟨c2, ct⟩, m0⟩ := q; obtain ⟨K1, E1⟩ := K.set tp ct 2
    refine .inr ⟨⟨c2, ct⟩, m0, ?_⟩
    have e43 : nb (bset b (64 + c) 2) 43 = nb b 43 := E1.2 43 (by decide) (by simp)
    split
    · rename_i h; rw [Fat.lt', bget_nb] at h; have h : c.toNat < nb b 43 := h
      obtain ⟨K2, E2, e⟩ := K1.num (i := 43) (by decide) c
      exact ⟨K2, (E1.more (by simp)).trans E2, by rw [show (43 : Nat) = (43 : UInt64).toNat from rfl, e]; show c.toNat = min (nb b 43) c.toNat; omega⟩
    · rename_i h; rw [Fat.lt', bget_nb] at h; have h : ¬ c.toNat < nb b 43 := h
      exact ⟨K1, E1.more (by simp), by rw [e43]; omega⟩
  · rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, u64_nat]; rintro ⟨⟨a, a'⟩, a''⟩; rw [bget_nb] at a'; have a' : c.toNat < V.top := b9 ▸ a'; rw [K.get tp a'] at a''; exact q ⟨⟨a, a'⟩, a''⟩)]
    exact .inl (bad_bad bl tp b9)
/-! ## One entry -/
theorem blank_eq (hx : x.length < 2 ^ 42) (m : Nat) : ∀ (p : UInt64) (l : List UInt8), l.length = m → At x p.toNat l → (Change.blank m x p = 1 ↔ l = List.replicate m 32) := by
  induction m with
  | zero => intro p l h _; rw [List.eq_nil_of_length_eq_zero h]; simp [Change.blank]
  | succ m ih =>
    intro p l h a; cases l with
    | nil => simp at h
    | cons b l =>
      have b0 := Fat.At.byte a hx 0 (by simp); rw [UInt64.add_zero] at b0
      have p1 : (p + 1).toNat = p.toNat + 1 := by have := a.1; rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have s := a.sub 1 m (by rw [h]; omega); rw [← p1] at s
      have s : At x (p + 1).toNat l := by have q : ((b :: l).drop 1).take m = l := by rw [List.drop_one, List.tail_cons, List.take_of_length_le (by simp at h; omega)]
                                          rwa [q] at s
      unfold Change.blank; rw [b0, List.replicate_succ, List.cons.injEq]
      have : (((b :: l).getD (UInt64.toNat 0) 0).toUInt64 == 32) = decide (b = 32) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact ⟨fun q => UInt8.toUInt64_inj.1 q, fun q => by rw [show ((b :: l).getD (UInt64.toNat 0) 0) = b from rfl, q]; rfl⟩
      rw [this]; by_cases q : b = 32
      · rw [if_pos (by simpa using q), ih _ _ (by simpa using h) s]; simp [q]
      · rw [if_neg (by simpa using q)]; simp [q]
theorem byte_is (b : UInt8) (k : UInt8) : (b.toUInt64 == k.toUInt64) = decide (b = k) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact ⟨fun q => UInt8.toUInt64_inj.1 q, fun q => by rw [q]⟩
theorem dot_eq (hx : x.length < 2 ^ 42) {p : UInt64} {e : List UInt8} (l : e.length = 32) (h : At x p.toNat e) : (Change.dot x p == 1) = decide (e.take 11 ∈ dots) := by
  have b0 := Fat.At.byte h hx 0 (by rw [l]; decide); rw [UInt64.add_zero] at b0
  have b1 := Fat.At.byte h hx 1 (by rw [l]; decide)
  have p2 : (p + 2).toNat = p.toNat + 2 := by have := h.1; rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have s := h.sub 2 9 (by rw [l]; decide); rw [← p2] at s
  have bl := blank_eq hx 9 (p + 2) _ (by rw [List.length_take, List.length_drop, l]; rfl) s
  obtain ⟨a, b, t, he⟩ : ∃ a b t, e = a :: b :: t := by
    cases e with
    | nil => simp at l
    | cons a e => cases e with
      | nil => simp at l
      | cons b t => exact ⟨a, b, t, rfl⟩
  subst he
  have tk : (a :: b :: t).take 11 = a :: b :: t.take 9 := rfl
  have dr : ((a :: b :: t).drop 2).take 9 = t.take 9 := rfl
  rw [dr] at bl; rw [tk]; unfold Change.dot
  rw [b0, b1, show ((a :: b :: t).getD (UInt64.toNat 0) 0) = a from rfl, show ((a :: b :: t).getD (UInt64.toNat 1) 0) = b from rfl, show (46 : UInt64) = (46 : UInt8).toUInt64 from rfl, show (32 : UInt64) = (32 : UInt8).toUInt64 from rfl, byte_is, byte_is, byte_is]
  have dt : (a :: b :: t.take 9 ∈ dots) ↔ a = 46 ∧ (b = 46 ∨ b = 32) ∧ t.take 9 = List.replicate 9 32 := by
    unfold dots; rw [show List.replicate 10 (32 : UInt8) = 32 :: List.replicate 9 32 from rfl]; simp only [List.mem_cons, List.cons.injEq, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩); exact ⟨h1, .inr h2, h3⟩; exact ⟨h1, .inl h2, h3⟩
    · rintro ⟨h1, h2 | h2, h3⟩; exact .inr ⟨h1, h2, h3⟩; exact .inl ⟨h1, h2, h3⟩
  simp only [dt, ← bl]
  by_cases a1 : a = 46
  · by_cases a2 : b = 46 ∨ b = 32
    · rw [if_pos (by simpa using a1), if_pos (by simpa using a2), Bool.eq_iff_iff, beq_iff_eq]; simp [a1, a2]
    · rw [if_pos (by simpa using a1), if_neg (by simpa using a2)]; simp [a2]
  · rw [if_neg (by simpa using a1)]; simp [a1]
/-- what one or more entries do to the marks: `f` are the clusters of the files among them -/
structure Marked (D : Disk) (V : Vol) (M : Nat → Nat) (b : Buf) (es : List (List UInt8)) (b' : Buf) (f : List (List Nat)) : Prop where
  files : (es.filter counts).mapM (own D V) = some f
  once : (f.flatten ++ subs (es.filter counts)).Nodup
  free : ∀ c ∈ f.flatten ++ subs (es.filter counts), ok V c ∧ M c = 0
  marks : Marks V b' fun d => if d ∈ f.flatten then 1 else if d ∈ subs (es.filter counts) then 2 else M d
  low : nb b' 43 ≤ nb b 43 ∧ ∀ c ∈ subs (es.filter counts), nb b' 43 ≤ c
  other : Else b b' [13, 43]
theorem Marked.none' {M b b'} (K : Marks V b' M) (E : Else b b' [13]) {es : List (List UInt8)} (h : es.filter counts = []) : Marked D V M b es b' [] := by
  refine ⟨by rw [h]; rfl, by rw [h]; exact List.nodup_nil, by rw [h]; simp [subs], by rw [h]; simpa [subs] using K, ⟨by rw [E.2 43 (by decide) (by decide)]; exact Nat.le_refl _, by rw [h]; simp [subs]⟩, E.more (by simp)⟩
theorem Marked.append {M b b' b''} {es es' : List (List UInt8)} {f f' : List (List Nat)} (A : Marked D V M b es b' f) (B : Marked D V (fun d => if d ∈ f.flatten then 1 else if d ∈ subs (es.filter counts) then 2 else M d) b' es' b'' f') : Marked D V M b (es ++ es') b'' (f ++ f') := by
  have key : ∀ c ∈ f'.flatten ++ subs (es'.filter counts), c ∉ f.flatten ∧ c ∉ subs (es.filter counts) ∧ M c = 0 := fun c m => by
    have := (B.free c m).2; split at this
    · cases this
    · split at this
      · cases this
      · exact ⟨by assumption, by assumption, this⟩
  have sb : subs ((es ++ es').filter counts) = subs (es.filter counts) ++ subs (es'.filter counts) := by rw [List.filter_append, subs_append]
  have oA := List.nodup_append.1 A.once; have oB := List.nodup_append.1 B.once
  refine ⟨by rw [List.filter_append, mapM_append]; exact ⟨f, f', A.files, B.files, rfl⟩, ?_, ?_, ⟨B.marks.long, fun d hd => ?_⟩, ⟨Nat.le_trans B.low.1 A.low.1, ?_⟩, A.other.trans B.other⟩
  · rw [sb, List.flatten_append]
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨oA.1, oB.1, fun a m c m' e => (key c (by simp [m'])).1 (e ▸ m)⟩, List.nodup_append.2 ⟨oA.2.1, oB.2.1, fun a m c m' e => (key c (List.mem_append_right _ m')).2.1 (e ▸ m)⟩, fun a m c m' e => ?_⟩
    subst e; rcases List.mem_append.1 m with m | m <;> rcases List.mem_append.1 m' with m' | m'
    · exact oA.2.2 a m a m' rfl
    · exact (key a (List.mem_append_right _ m')).1 m
    · exact (key a (List.mem_append_left _ m)).2.1 m'
    · exact oB.2.2 a m a m' rfl
  · intro c m; rw [sb, List.flatten_append] at m; simp only [List.mem_append] at m
    rcases m with (m | m) | (m | m)
    · exact A.free c (by simp only [List.mem_append]; exact .inl m)
    · exact ⟨(B.free c (List.mem_append_left _ m)).1, (key c (List.mem_append_left _ m)).2.2⟩
    · exact A.free c (by simp only [List.mem_append]; exact .inr m)
    · exact ⟨(B.free c (List.mem_append_right _ m)).1, (key c (List.mem_append_right _ m)).2.2⟩
  · rw [B.marks.mark d hd, sb, List.flatten_append]; simp only [List.mem_append]
    by_cases a : d ∈ f'.flatten
    · rw [if_pos a, if_pos (.inr a)]
    · rw [if_neg a]; by_cases a2 : d ∈ subs (es'.filter counts)
      · have k := key d (List.mem_append_right _ a2); rw [if_pos a2, if_neg (by rintro (h | h); exact k.1 h; exact a h), if_pos (.inr a2)]
      · rw [if_neg a2]; simp only [a, a2, or_false]
  · intro c m; rw [sb] at m; rcases List.mem_append.1 m with m | m
    · exact Nat.le_trans B.low.1 (A.low.2 c m)
    · exact B.low.2 c m
/-- how many clusters so many bytes need, from the buffer -/
theorem need_buf (pos : 0 < V.per) (per : V.per ≤ 128) {z s : UInt64} (hs : s.toNat = V.per) (hz : z.toNat < 2 ^ 40) : (Change.need z s).toNat = (z.toNat + V.per * 512 - 1) / (V.per * 512) := by
  have m : (s * 512).toNat = V.per * 512 := by rw [UInt64.toNat_mul, hs]; simp only [UInt64.reduceToNat]; omega
  unfold Change.need
  rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, m]; simp only [UInt64.reduceToNat]; omega), UInt64.toNat_add, m]
  congr 1; simp only [UInt64.reduceToNat]; omega
theorem clu_eq (hx : x.length < 2 ^ 42) {p : UInt64} {e : List UInt8} (l : e.length = 32) (h : At x p.toNat e) : (Change.clu x p).toNat = cluster e := by
  have a := h.l2 hx 26 (by rw [l]; decide); have b := h.l2 hx 20 (by rw [l]; decide)
  rw [show Fat.l2 = Change.l2 from rfl] at a b
  have a' := Fat.le_lt e 2 26; have b' := Fat.le_lt e 2 20
  unfold Change.clu cluster; rw [UInt64.toNat_add, UInt64.toNat_mul, a, b]; simp only [UInt64.reduceToNat]; omega
attribute [local irreducible] Change.file Change.dir Change.need Change.dot Change.clu
/-- **one entry** -/
theorem entry_marks (W : View x n D V) (per : V.per ≤ 128) {p : UInt64} {e : List UInt8} (l : e.length = 32) (h : At x p.toNat e) {b : Buf} {M : Nat → Nat} (K : Marks V b M) (b9 : nb b 9 = V.top) (b4 : nb b 4 = V.per) :
    Bad (Change.entry x (Change.tAB x) p b) ∨ ∃ f, Marked D V M b [e] (Change.entry x (Change.tAB x) p b) f := by
  have tp := W.top
  have hx : x.length < 2 ^ 42 := by have := W.small; omega
  have bl : 64 ≤ b.length := by have := K.long; omega
  have q0 := Fat.At.byte h hx 0 (by rw [l]; decide); rw [UInt64.add_zero] at q0
  have q11 := Fat.At.byte h hx 11 (by rw [l]; decide)
  have q28 := h.l4 hx 28 (by rw [l]; decide); rw [show Fat.l4 = Change.l4 from rfl] at q28
  simp only [UInt64.reduceToNat] at q0 q11 q28
  have cl := clu_eq hx l h
  have li : (rd x p == 0xE5 || rd x (p + 11) &&& 8 != 0) = !Dir.listed e := by
    rw [q0, q11, show (0xE5 : UInt64) = (0xE5 : UInt8).toUInt64 from rfl, byte_is, bne, Fat.bit8]; unfold Dir.listed
    by_cases a : e.getD 0 0 = 0xE5 <;> by_cases c : e.getD 11 0 &&& 8 = 0 <;> simp [a, c]
  have dr : (rd x (p + 11) &&& 16 != 0) = decide (isDir e) := by
    rw [q11, bne, Fat.bit16]; unfold isDir; by_cases c : e.getD 11 0 &&& 16 = 0 <;> simp [c]
  unfold Change.entry; rw [li, dr, dot_eq hx l h]
  by_cases c1 : Dir.listed e = true
  · rw [if_neg (by simp [c1])]; by_cases c2 : e.take 11 ∈ dots
    · rw [if_pos (by simpa using c2)]; exact .inr ⟨[], .none' K (.refl _ _) (by simp [counts, c2])⟩
    · have ct : counts e = true := counts_of c1 c2
      have fl : [e].filter counts = [e] := by rw [List.filter_cons_of_pos ct]; rfl
      rw [if_neg (by simpa using c2)]; by_cases c3 : isDir e
      · rw [if_pos (by simpa using c3)]
        rcases dir_marks W.top (c := Change.clu x p) K b9 with a | ⟨a1, a2, a3, a4, a5⟩
        · exact .inl a
        · rw [cl] at a1 a2 a3 a5
          have sb : subs [e] = [cluster e] := by simp [subs, c3]
          refine .inr ⟨[[]], by rw [fl]; unfold own; simp [c3], by rw [fl, sb]; simp, by rw [fl, sb]; simpa using ⟨a1, a2⟩, ?_, ?_, a4.more (by simp)⟩
          · rw [fl, sb]; simpa using a3
          · rw [fl, sb, a5]; exact ⟨Nat.min_le_left _ _, fun c m => by rw [List.mem_singleton.1 m]; exact Nat.min_le_right _ _⟩
      · rw [if_neg (by simpa using c3)]
        have sb : subs [e] = [] := by simp [subs, c3]
        by_cases z : le e 28 4 = 0
        · rw [if_pos (by rw [beq_iff_eq, u64_nat, q28]; exact z)]; by_cases c0 : cluster e = 0
          · rw [if_pos (by rw [beq_iff_eq, u64_nat, cl]; exact c0)]
            exact .inr ⟨[[]], by rw [fl]; unfold own; simp [c3, z, c0], by rw [fl, sb]; simp, by rw [fl, sb]; simp, by rw [fl, sb]; simpa using K, by rw [fl, sb]; simp, .refl _ _⟩
          · rw [if_neg (by rw [beq_iff_eq, u64_nat, cl]; exact c0)]; exact .inl (bad_bad bl tp b9)
        · rw [if_neg (by rw [beq_iff_eq, u64_nat, q28]; exact z)]; dsimp only
          have l28 := Fat.le_lt e 4 28
          have nd : (Change.need (Change.l4 x (p + 28)) (bget b 4)).toNat = (le e 28 4 + V.per * 512 - 1) / (V.per * 512) := by rw [need_buf (s := bget b 4) W.fits.per per b4 (by rw [q28]; omega), q28]
          have c32 : (Change.clu x p).toNat < 2 ^ 32 := by rw [cl]; unfold cluster; have := Fat.le_lt e 2 26; have := Fat.le_lt e 2 20; omega
          rcases file_marks W 65537 (Change.clu x p) (Change.need (Change.l4 x (p + 28)) (bget b 4)) b M K b9 c32 with a | ⟨cs, a1, a2, a3, a4, a5⟩
          · exact .inl a
          · rw [nd, cl] at a1
            refine .inr ⟨[cs], by rw [fl]; simp only [List.mapM_cons, List.mapM_nil]; unfold own; rw [if_neg c3, if_neg z, a1]; rfl, by rw [fl, sb]; simpa using a2, by rw [fl, sb]; simpa using a3, by rw [fl, sb]; simpa using a4, ?_, a5.more (by simp)⟩
            rw [fl, sb]; exact ⟨by rw [a5.2 43 (by decide) (by simp)]; exact Nat.le_refl _, by simp⟩
  · rw [if_pos (by simp [c1])]; exact .inr ⟨[], .none' K (.refl _ _) (by simp [counts, c1])⟩
/-- the entries of a cluster, up to the end of the directory -/
theorem ents_marks (W : View x n D V) (per : V.per ≤ 128) (R : List (List UInt8)) : ∀ (m : Nat) (p e : UInt64) (b : Buf) (M : Nat → Nat), R.length ≤ m → (∀ i r, R[i]? = some r → r.length = 32 ∧ At x (p.toNat + 32 * i) r) → e.toNat = p.toNat + 32 * R.length → e.toNat < 2 ^ 40 → Marks V b M → nb b 9 = V.top → nb b 4 = V.per →
    Bad (Change.ents m x (Change.tAB x) p e b) ∨ ∃ f, Marked D V M b (R.takeWhile live) (Change.ents m x (Change.tAB x) p e b) f ∧ nb (Change.ents m x (Change.tAB x) p e b) 13 = if R.all live then nb b 13 else 1 := by
  have hx : x.length < 2 ^ 42 := by have := W.small; omega
  induction R with
  | nil =>
    intro m p e b M _ _ he _ K _ _; have : Change.ents m x (Change.tAB x) p e b = b := by
      cases m with
      | zero => rfl
      | succ m => unfold Change.ents; rw [if_neg (by rw [Fat.lt', he]; simp)]
    rw [this]; exact .inr ⟨[], .none' K (.refl _ _) rfl, rfl⟩
  | cons r R ih =>
    intro m p e b M hm hr he e40 K b9 b4
    obtain ⟨m, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by simp at hm; omega⟩
    obtain ⟨rl, ra⟩ := hr 0 r rfl; rw [Nat.mul_zero, Nat.add_zero] at ra
    have bl : 64 ≤ b.length := by have := K.long; omega
    have q0 := Fat.At.byte ra hx 0 (by rw [rl]; decide); rw [UInt64.add_zero] at q0; simp only [UInt64.reduceToNat] at q0
    rw [List.length_cons] at he
    unfold Change.ents; rw [if_pos (by rw [Fat.lt', he]; omega), q0, show (0 : UInt64) = (0 : UInt8).toUInt64 from rfl, byte_is]
    by_cases d : r.getD 0 0 = 0
    · rw [if_pos (by simpa using d)]
      have lv : live r = false := by unfold live; rw [d]; rfl
      obtain ⟨K1, E1, e13⟩ := K.num (i := 13) (by decide) 1
      rw [List.takeWhile_cons_of_neg (by rw [lv]; simp), List.all_cons, lv]
      exact .inr ⟨[], .none' K1 E1 rfl, e13⟩
    · rw [if_neg (by simpa using d)]
      have lv : live r = true := by unfold live; simpa using d
      rcases entry_marks W per rl ra K b9 b4 with a | ⟨f1, F1⟩
      · exact .inl (a.ents _ _ _ _ _)
      · have p1 : (p + 32).toNat = p.toNat + 32 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        rcases ih m (p + 32) e _ _ (by simp at hm; omega) (fun i q hq => by
            have := hr (i + 1) q (by simpa using hq); rw [p1, show p.toNat + 32 + 32 * i = p.toNat + 32 * (i + 1) by omega]; exact this) (by rw [p1, he]; omega) e40 F1.marks
            (by rw [F1.other.2 9 (by decide) (by decide)]; exact b9) (by rw [F1.other.2 4 (by decide) (by decide)]; exact b4) with a | ⟨f2, F2, e2⟩
        · exact .inl a
        · rw [List.takeWhile_cons_of_pos lv, List.all_cons, lv, Bool.true_and, e2]
          refine .inr ⟨f1 ++ f2, F1.append F2, ?_⟩
          have : nb (Change.entry x (Change.tAB x) p b) 13 = nb b 13 := entry_13 (by have := W.top; omega) _ _ _
          rw [this]
end Files
