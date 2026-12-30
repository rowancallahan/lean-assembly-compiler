-- SPDX-License-Identifier: GPL-2.0-only
import NanoSectors
/-! # nano = Lean, 4: the last round of delete, rmdir and rename -/
namespace Files
open Fat (At le Vol ok first)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {data : List UInt8}
/-! ## The buffer at the beginning -/
theorem nums_eq (x : List UInt8) (n : Nat) : ∀ (i : UInt64) (b : Buf), Change.nums n x i b = b ++ (List.range n).map fun j => Change.g x (i + .ofNat j) := by
  induction n with
  | zero => intro i b; simp [Change.nums]
  | succ n ih =>
    intro i b; rw [Change.nums, ih, List.range_succ_eq_map, List.map_cons, List.map_map]; unfold bpush; rw [List.append_assoc]; congr 1
    rw [List.singleton_append]; congr 1
    · simp
    · congr 1; funext j; simp only [Function.comp]; congr 1; rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.1; simp; omega
theorem zeros_eq (n : Nat) : ∀ (k : UInt64) (b : Buf), k.toNat ≤ n → Change.zeros n k b = b ++ List.replicate k.toNat 0 := by
  induction n with
  | zero => intro k b h; rw [show k.toNat = 0 by omega]; simp [Change.zeros]
  | succ n ih =>
    intro k b h; unfold Change.zeros; split
    · rename_i e; rw [Fat.eq'] at e; have e : k.toNat = 0 := by simpa using e
      rw [e]; simp
    · rename_i e; rw [Fat.eq'] at e; have e : k.toNat ≠ 0 := by simpa using e
      have k1 : (k - 1).toNat = k.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; rfl
      rw [ih _ _ (by omega), k1]; unfold bpush; rw [List.append_assoc]; congr 1
      obtain ⟨m, hm⟩ : ∃ m, k.toNat = m + 1 := ⟨k.toNat - 1, by omega⟩
      rw [hm, List.replicate_succ]; rfl
theorem nums_len (x : List UInt8) : (Change.nums 64 x 0 bnew).length = 64 := by rw [nums_eq]; simp [bnew]
theorem nums_get (x : List UInt8) (r : Buf) (i : UInt64) (h : i.toNat < 64) : bget (Change.nums 64 x 0 bnew ++ r) i = Change.g x i := by
  unfold bget; rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [nums_len]; exact h), nums_eq]
  simp only [bnew, List.nil_append, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some]; congr 1; apply UInt64.toNat_inj.1; simp
/-- the buffer at the beginning of the last round -/
theorem zero_words (W : View x n D V) : Words x V (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew)) fun _ => 0 := by
  have t := W.below; have := W.top; unfold nr at t
  rw [zeros_eq _ _ _ (by omega), t]
  refine ⟨by rw [List.length_append, nums_len, List.length_replicate]; omega, fun i h _ _ _ => nums_get x _ i h, fun c hc => ?_⟩
  unfold nb; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [nums_len]; omega), nums_len, List.getElem?_replicate, if_pos (by omega)]; rfl
/-- one word is changed -/
theorem Words.set {b : Buf} {w : Nat → Nat} (B : Words x V b w) (t : V.top ≤ 65536) {c : UInt64} (h : c.toNat < V.top) (m : UInt64) : Words x V (bset b (64 + c) m) fun d => if d = c.toNat then m.toNat else w d := by
  have e : (64 + c).toNat = 64 + c.toNat := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  refine ⟨by unfold bset; rw [List.length_set]; exact B.long, fun i a b c' d => ?_, fun d hd => ?_⟩
  · rw [← B.same i a b c' d]; unfold bset bget; rw [e, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
  · have := B.long; unfold bset nb; rw [e, List.getD_eq_getElem?_getD]; by_cases q : d = c.toNat
    · subst q; rw [List.getElem?_set_self (by omega), if_pos rfl]; rfl
    · rw [List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD, if_neg q]; exact B.word d hd
/-! ## A chain -/
/-- the chain from `c` on: these clusters, and then its end -/
def Chained (D : Disk) (V : Vol) : Nat → List Nat → Prop
  | c, [] => 0x0FFFFFF8 ≤ c
  | c, d :: l => d = c ∧ ok V c ∧ Chained D V (Fat.after D V c) l
theorem run_chained (n : Nat) : ∀ {c l}, run D V n c = some l → Chained D V c l ∧ l ≠ [] := by
  induction n with
  | zero => intro c l h; cases h
  | succ n ih =>
    intro c l h; unfold run at h; split at h
    · rename_i o; split at h
      · rename_i e; injection h with h; subst h; exact ⟨⟨rfl, o, e⟩, by simp⟩
      · obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨⟨rfl, o, (ih h1).1⟩, by simp⟩
    · cases h
theorem chain_chained (n : Nat) : ∀ {c l}, Fat.chain D V n c = some l → Chained D V c l ∧ l.length = n := by
  induction n with
  | zero => intro c l h; unfold Fat.chain at h; split at h
            · injection h with h; subst h; exact ⟨by assumption, rfl⟩
            · cases h
  | succ n ih =>
    intro c l h; unfold Fat.chain at h; split at h
    · rename_i o; obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 h; have := ih h1; exact ⟨⟨rfl, o, this.1⟩, by simp [this.2]⟩
    · cases h
/-- the old chain becomes free later -/
theorem old_words (W : View x n D V) (k : Nat) : ∀ (l : List Nat) (c : UInt64) (b : Buf) (w : Nat → Nat), Chained D V c.toNat l → l.length ≤ k → Words x V b w →
    Words x V (Change.old k x (Change.tAB x) c b) fun d => if d ∈ l then 4 else w d := by
  induction k with
  | zero =>
    intro l c b w _ h B; cases l with
    | nil => simpa [Change.old] using B
    | cons _ _ => simp at h
  | succ k ih =>
    intro l c b w h z B; unfold Change.old; cases l with
    | nil => rw [if_neg (by rw [Fat.lt']; have : 0x0FFFFFF8 ≤ c.toNat := h; simp only [UInt64.reduceToNat]; omega)]; simpa using B
    | cons d l =>
      obtain ⟨rfl, o, r⟩ := h; have tp := W.top
      rw [if_pos (by rw [Fat.lt']; have := o.2; simp only [UInt64.reduceToNat]; omega)]
      rw [← W.nx o.2] at r
      have := ih l _ _ _ r (by simpa using z) (B.set tp o.2 4)
      refine ⟨this.long, this.same, fun e he => ?_⟩
      rw [this.word e he]; by_cases q : e ∈ l
      · rw [if_pos q, if_pos (by simp [q])]
      · rw [if_neg q]; by_cases q' : e = c.toNat
        · rw [if_pos q', if_pos (by simp [q'])]; rfl
        · rw [if_neg q', if_neg (by simp [q, q'])]
/-! ## New numbers in the table, from the words -/
theorem and7 (m : UInt64) : (m &&& 7).toNat = m.toNat % 8 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod m.toNat 3
theorem num_nat (v m w : UInt64) (h : v.toNat < 2 ^ 32) (h' : m.toNat < 2 ^ 32) : (Change.num v m w).toNat = if m.toNat % 8 = 5 ∨ (m.toNat % 8 = 6 ∧ w.toNat = 2) then v.toNat / 2 ^ 28 * 2 ^ 28 + m.toNat / 8 else if m.toNat % 8 = 4 ∧ w.toNat = 2 then v.toNat / 2 ^ 28 * 2 ^ 28 else v.toNat := by
  have a := Fat.and28 v
  have s : (v - (v &&& 0x0FFFFFFF)).toNat = v.toNat / 2 ^ 28 * 2 ^ 28 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, a]; omega), a]; omega
  have t : (m >>> 3).toNat = m.toNat / 8 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  unfold Change.num; dsimp only
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, u64_nat, and7, UInt64.reduceToNat]
  split
  · rw [UInt64.toNat_add, s, t]; omega
  · split
    · exact s
    · rfl
/-- `Fresh` from numbers: `ws c` is the word of cluster `c` -/
theorem fresh_of (W : View x n D V) {b : Buf} {ws : Nat → Nat} (B : Words x V b ws) {E : Disk} {new : List (Nat × Nat)} {w : UInt64} (full : Full E) (zero : E 0 = D 0) (keys : (new.map (·.1)).Nodup) (below : ∀ y ∈ new, y.1 < V.top ∧ y.2 < 2 ^ 28)
    (small : ∀ c < V.top, ws c < 2 ^ 32)
    (hit : ∀ c < V.top, ((ws c % 8 = 5 ∧ w = 1) ∨ (w = 2 ∧ (ws c = 4 ∨ ws c % 8 = 6))) ↔ ∃ a, (c, a) ∈ new)
    (same : ∀ c, V.top ≤ c → c < 128 * ((V.top + 127) / 128) → le (E (V.table + c / 128)) (c % 128 * 4) 4 = le (D (V.table + c / 128)) (c % 128 * 4) 4)
    (num : ∀ c < V.top, let v := le (D (V.table + c / 128)) (c % 128 * 4) 4
      (if ws c % 8 = 5 ∨ (ws c % 8 = 6 ∧ w = 2) then v / 2 ^ 28 * 2 ^ 28 + ws c / 8 else if ws c % 8 = 4 ∧ w = 2 then v / 2 ^ 28 * 2 ^ 28 else v) = newer E V new c) : Fresh x D E V new b w := by
  have b9 : (bget b 9).toNat = V.top := by rw [B.same 9 (by decide) (by decide) (by decide) (by decide)]; exact W.below
  have word : ∀ c : UInt64, (Change.word c b).toNat = if c.toNat < V.top then ws c.toNat else 0 := fun c => by
    unfold Change.word; by_cases h : c.toNat < V.top
    · rw [if_pos (by rw [Fat.lt', b9]; exact h), if_pos h, B.get h W.top]
    · rw [if_neg (by rw [Fat.lt', b9]; exact h), if_neg h]; rfl
  refine ⟨full, zero, keys, below, fun c hc => ?_, fun c hc => ?_⟩
  · unfold Hit; simp only [u64_nat (Change.word c b), u64_nat (_ &&& 7), and7, word, UInt64.reduceToNat]; by_cases h : c.toNat < V.top
    · simp only [if_pos h]; exact hit _ h
    · simp only [if_neg h]; constructor
      · intro q; omega
      · rintro ⟨a, m⟩; exact absurd (below _ m).1 h
  · have e := W.entry hc
    have ls : (Change.word c b).toNat < 2 ^ 32 := by
      rw [word]; split
      · exact small _ (by assumption)
      · decide
    rw [num_nat _ _ _ (by rw [e]; exact Fat.le_lt _ 4 _) ls, word, e]
    by_cases h : c.toNat < V.top
    · rw [← num _ h]; simp only [if_pos h, u64_nat w, UInt64.reduceToNat]
    · simp only [if_neg h]; unfold newer; dsimp only
      rw [List.find?_eq_none.2 fun y m => by simp only [decide_eq_true_eq]; intro q; exact h (q ▸ (below y m).1), same _ (by omega) hc]; simp
theorem find_zero {l : List Nat} (c : Nat) : (l.map fun c => (c, 0)).find? (·.1 = c) = if c ∈ l then some (c, 0) else none := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : a = c
                   · subst h; simp
                   · rw [List.map_cons, List.find?_cons_of_neg (by simpa using h), ih]; simp [Ne.symm h]
theorem mem_zero {l : List Nat} (c : Nat) : (∃ a, (c, a) ∈ l.map fun c => (c, 0)) ↔ c ∈ l := by
  constructor
  · rintro ⟨a, m⟩; obtain ⟨d, m', e⟩ := List.mem_map.1 m; injection e with e1 _; subst e1; exact m'
  · intro m; exact ⟨0, List.mem_map.2 ⟨c, m, rfl⟩⟩
theorem newer_zero (E : Disk) (V : Vol) (l : List Nat) (c : Nat) : newer E V (l.map (·, 0)) c = if c ∈ l then le (E (V.table + c / 128)) (c % 128 * 4) 4 / 2 ^ 28 * 2 ^ 28 else le (E (V.table + c / 128)) (c % 128 * 4) 4 := by
  unfold newer; dsimp only; rw [find_zero]; split
  · rename_i h; split at h
    · injection h with h; injection h with _ h; rw [← h, Nat.add_zero, if_pos (by assumption)]
    · cases h
  · rename_i h; split at h
    · cases h
    · rw [if_neg (by assumption)]
/-- a chain becomes free -/
theorem fresh_free (W : View x n D V) {b : Buf} {l : List Nat} (B : Words x V b fun d => if d ∈ l then 4 else 0) (s : l.Nodup) (h : ∀ c ∈ l, c < V.top) : Fresh x D D V (l.map (·, 0)) b 2 := by
  refine fresh_of W B W.fits.full rfl (by rw [List.map_map]; simpa [Function.comp_def] using s) (fun y m => ?_) (fun c _ => ?_) (fun c hc => ?_) (fun _ _ _ => rfl) fun c hc => ?_
  · obtain ⟨c, m', rfl⟩ := List.mem_map.1 m; exact ⟨h c m', Nat.two_pow_pos 28⟩
  · split <;> exact Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (n := 2) (by decide) (show 3 ≤ 32 by decide))
  · rw [mem_zero]; by_cases q : c ∈ l
    · simp only [if_pos q, q]; decide
    · simp only [if_neg q, q]; decide
  · intro v; rw [newer_zero]; by_cases q : c ∈ l
    · rw [if_pos q, if_pos q, if_neg (by decide), if_pos (by decide)]
    · rw [if_neg q, if_neg q, if_neg (by decide), if_neg (by decide)]
/-! ## Groups of orders -/
theorem orders_cons (g : Writes) (gs : List Writes) : orders (g :: gs) = (if g = [] then [] else wr g ++ [.flush]) ++ orders gs := by
  unfold orders; rw [List.filter_cons]; by_cases h : g = []
  · subst h; simp
  · rw [if_pos (by simpa using h), if_neg h, List.flatMap_cons]; rfl
theorem wr_append (a b : Writes) : wr (a ++ b) = wr a ++ wr b := by simp [wr]
theorem table_none {E : Disk} (h0 : E 0 = D 0) (F : Fits n D V) {new : List (Nat × Nat)} (k : ∀ y ∈ new, y.1 < V.top) : table E V new = [] ↔ new = [] := by
  constructor
  · intro h; cases new with
    | nil => rfl
    | cons y new => obtain ⟨b, m⟩ := table_has F h0 (new := y :: new) (x := y) (by simp) (k y (by simp)); rw [h] at m; cases m
  · rintro rfl; rw [table_eq h0]; simp
/-! ## The sectors without the pieces -/
theorem sub_nat (a b : UInt64) : (if a < b then b - a else 0).toNat = b.toNat - a.toNat := by
  split
  · rename_i h; rw [Fat.lt'] at h; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)]
  · rename_i h; rw [Fat.lt'] at h; rw [show b.toNat - a.toNat = 0 by omega]; rfl
theorem nam_nat (x : List UInt8) : (Change.nam x).toNat = 256 + 11 * nr x 3 := by
  have q := nr_lt x 3; unfold Change.nam nr at *; generalize Change.g x 3 = a at *
  rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
theorem nam_pos (x : List UInt8) : Change.nam x ≠ 0 := by rw [ne_eq, u64_nat, nam_nat]; simp only [UInt64.reduceToNat]; omega
/-- how many pieces go -/
def few (x : List UInt8) : UInt64 := if 20 < Change.g x 49 then 20 else Change.g x 49
theorem few_nat (x : List UInt8) : (few x).toNat = min 20 (nr x 49) := by
  unfold few nr; split
  · rename_i h; rw [Fat.lt'] at h; have h : 20 < (Change.g x 49).toNat := h; rw [show (20 : UInt64).toNat = 20 from rfl]; omega
  · rename_i h; rw [Fat.lt'] at h; have h : ¬ 20 < (Change.g x 49).toNat := h; omega
theorem dead_len (b l e) : (dead b l e).length = 512 := by simp [dead]
theorem dead_get (b : List UInt8) (l e j : Nat) (h : j < 512) : (dead b l e).getD j 0 = if j % 32 = 0 ∧ l ≤ j / 32 ∧ j / 32 < e then 0xE5 else b.getD j 0 := by
  unfold dead; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl
theorem cut_dead (hx : x.length < 2 ^ 42) (hD : Full D) {p l : UInt64} {s : Nat} (h : At x p.toNat (D s)) (o : List UInt8) : Change.cut 512 x p 0 l 16 0 o = o ++ dead (D s) l.toNat 16 :=
  cut_eq hx (hD s) h (dead_len _ _ _) o fun j hj => by rw [dead_get _ _ _ _ hj]; simp
/-- how many pieces are in the sectors before -/
def over (x : List UInt8) : UInt64 := if Change.g x 20 < few x then few x - Change.g x 20 else 0
def over2 (x : List UInt8) : UInt64 := if 16 < over x then over x - 16 else 0
def before1 (x r : List UInt8) : List UInt8 := if over x != 0 then Change.cut 512 x (Change.ans x + 512) 0 (if over x < 16 then 16 - over x else 0) 16 0 (Change.rcd r 2 (Change.g x 34) 0) else r
def before2 (x s : List UInt8) : List UInt8 := if over2 x != 0 then Change.cut 512 x (Change.ans x + 1536) 0 (16 - over2 x) 16 0 (Change.rcd s 2 (Change.g x 54) 0) else s
theorem Says.sector {o : List UInt8} {s : UInt64} {b : List UInt8} (hs : s.toNat < 2 ^ 32) (h : b.length = 512) : Says D data o (Change.rcd o 2 s 0 ++ b) [.write s.toNat b] := by
  rw [rcd_num, List.append_assoc]; exact Says.write hs h
/-- the last two steps of `gone`: the sectors before -/
theorem before_says (W : View x n D V) (F : Four x D V) {X : List (Nat × Nat)} (S : Spots X (nr x 19, nr x 20) (min 20 (nr x 49)) (nr x 34) (nr x 54)) (r : List UInt8) :
    Says D data r (before2 x (before1 x r)) (wr (others D (nr x 19) ((X.reverse.take (min 20 (nr x 49))).map (slotOf D)))) ∧ (over x != 0) = decide (others D (nr x 19) ((X.reverse.take (min 20 (nr x 49))).map (slotOf D)) ≠ []) := by
  generalize hj' : over x = j; generalize hk' : over2 x = k; have hx : x.length < 2 ^ 42 := by have := W.small; omega
  have hj : j.toNat = min 20 (nr x 49) - nr x 20 := by rw [← few_nat, ← hj']; exact sub_nat _ _
  have hk : k.toNat = min 20 (nr x 49) - nr x 20 - 16 := by rw [← hj, ← hk', ← hj']; exact sub_nat 16 _
  have hl : (if j < 16 then 16 - j else 0).toNat = 16 - (min 20 (nr x 49) - nr x 20) := by rw [← hj]; exact sub_nat j 16
  have hm : k ≠ 0 → (16 - k).toNat = 16 - (min 20 (nr x 49) - nr x 20 - 16) := fun _ => by rw [← hk, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hk]; simp only [UInt64.reduceToNat]; omega)]; rfl
  have j0 : (j != 0) = decide (nr x 20 < min 20 (nr x 49)) := by rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, u64_nat, hj, decide_eq_true_iff]; simp only [UInt64.reduceToNat]; omega
  have k0 : (k != 0) = decide (nr x 20 + 16 < min 20 (nr x 49)) := by rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, u64_nat, hk, decide_eq_true_iff]; simp only [UInt64.reduceToNat]; omega
  have O := (S.sectors W.fits.full (by omega)).2; dsimp only at O
  rw [O, j0]; constructor
  · rw [wr_append]; refine Says.trans (o' := before1 x r) ?_ ?_
    · unfold before1; rw [hj', j0]; by_cases q : nr x 20 < min 20 (nr x 49)
      · rw [if_pos (by simpa using q), if_pos q, cut_dead hx W.fits.full F.two, hl]; exact Says.sector (nr_lt x 34) (dead_len _ _ _)
      · rw [if_neg (by simpa using q), if_neg q]; exact .refl _
    · generalize before1 x r = s; unfold before2; rw [hk']; by_cases q : nr x 20 + 16 < min 20 (nr x 49)
      · rw [k0, if_pos (by simpa using q), if_pos q, cut_dead hx W.fits.full F.four', hm (by rw [ne_eq, u64_nat, hk]; simp only [UInt64.reduceToNat]; omega)]; exact Says.sector (nr_lt x 54) (dead_len _ _ _)
      · rw [k0, if_neg (by simpa using q), if_neg q]; exact .refl _
  · by_cases q : nr x 20 < min 20 (nr x 49)
    · simp [q]
    · simp [q]; omega
/-- the sector of the entry: the pieces in front of it, and it, are deleted -/
theorem entry_gone (W : View x n D V) (F : Four x D V) {X : List (Nat × Nat)} (S : Spots X (nr x 19, nr x 20) (min 20 (nr x 49)) (nr x 34) (nr x 54)) (h16 : nr x 20 < 16) (o : List UInt8) :
    let c := switched D (nr x 19, nr x 20) (((X.reverse.take (min 20 (nr x 49))).map (slotOf D)).filter (·.sector = nr x 19)) [0xE5]
    c.length = 512 ∧ Change.cut 512 x (Change.ans x) 0 (if few x < Change.g x 20 then Change.g x 20 - few x else 0) (Change.g x 20 + 1) 0 o = o ++ c := by
  intro c; have hx : x.length < 2 ^ 42 := by have := W.small; omega
  have hD := W.fits.full; have g20 : (Change.g x 20).toNat = nr x 20 := rfl
  have K := (S.sectors hD (by omega)).1; dsimp only at K
  have pl : (patch (D (nr x 19)) (32 * nr x 20) [0xE5]).length = 512 := by rw [patch_len (by rw [hD]; simp; omega), hD]
  have cl : c.length = 512 := kills_len _ _ pl fun q m => by have := (K q.at').1 ⟨q, m, rfl⟩; omega
  refine ⟨cl, cut_eq hx (hD _) F.one cl o fun j hj => ?_⟩
  have hl : (if few x < Change.g x 20 then Change.g x 20 - few x else 0).toNat = nr x 20 - min 20 (nr x 49) := by rw [← few_nat]; exact sub_nat _ _
  have e1 : (Change.g x 20 + 1).toNat = nr x 20 + 1 := by rw [UInt64.toNat_add, g20]; simp only [UInt64.reduceToNat]; omega
  rw [hl, e1]; show (switched _ _ _ _).getD j 0 = _
  unfold switched; rw [kills_when pl (by omega) K j hj]
  by_cases q : j = 32 * nr x 20
  · have := patch_in (b := D (nr x 19)) (new := [0xE5]) (i := 32 * nr x 20) (j := 0) (by rw [hD]; simp; omega) (by simp)
    rw [Nat.add_zero, ← q] at this; rw [← q, this, show ([0xE5] : List UInt8).getD 0 0 = 0xE5 from rfl, ite_self, if_pos (by omega)]
  · rw [patch_get (by rw [hD]; simp; omega) (by simp; omega)]
    by_cases r : j % 32 = 0 ∧ nr x 20 - min 20 (nr x 49) ≤ j / 32 ∧ j / 32 < nr x 20
    · rw [if_pos r, if_pos (by omega)]
    · rw [if_neg r, if_neg (by omega), if_neg (by simp)]
attribute [local irreducible] Change.cut Change.zeros Change.old Change.table Change.count Change.known Change.nums Change.rcd Change.tAB Change.ans Change.w4
/-- the first group: the count -/
def counted (x : List UInt8) : List UInt8 := if Change.g x 47 != 3 && Change.known x (Change.ans x + 1024) == 1 then Change.rcd (Change.count x (Change.ans x + 1024) (Change.w4 [] 0)) 4 0 0 else Change.w4 [] 0
/-- the second: the sector of the entry -/
def entried (x o : List UInt8) : List UInt8 := Change.rcd (Change.cut 512 x (Change.ans x) 0 (if few x < Change.g x 20 then Change.g x 20 - few x else 0) (if Change.g x 47 == 3 then Change.g x 20 else Change.g x 20 + 1) (if Change.g x 47 == 3 then Change.nam x else 0) (Change.rcd o 2 (Change.g x 19) 0)) 4 0 0
def goes (x : List UInt8) : Bool := Change.g x 47 == 5 || (Change.g x 47 == 2 && Change.g x 22 != 0)
/-- the third: the old chain and the sectors before -/
def rest (x : List UInt8) (b : Buf) (q : List UInt8) : List UInt8 :=
  let t := before2 x (before1 x (if goes x then Change.table x (Change.tAB x) 2 (Change.old 65536 x (Change.tAB x) (Change.g x 21) b) q else q))
  if goes x || over x != 0 then Change.rcd t 4 0 0 else t
theorem gone_eq (x : List UInt8) (b : Buf) : Change.gone x (Change.tAB x) b = Change.fin (rest x b (entried x (counted x))) := by
  unfold Change.gone rest entried counted before2 before1 over2 over goes few; dsimp only
  have z : ((0 : Nat) == 1) = false := by decide
  have w : ((1 : Nat) == 1) = true := by decide
  cases (Change.g x 47 == 5 || (Change.g x 47 == 2 && Change.g x 22 != 0))
  · simp only [if_false, Bool.false_eq_true]; rw [z]; simp only [if_false, Bool.false_eq_true]
  · simp only [if_true]; rw [w]; simp only [if_true]
/-- **delete and rmdir: the last round gives Lean's orders** -/
theorem gone_removes (W : View x n D V) (F : Four x D V) {X : List (Nat × Nat)} (S : Spots X (nr x 19, nr x 20) (min 20 (nr x 49)) (nr x 34) (nr x 54)) (h16 : nr x 20 < 16)
    (op : nr x 47 = 2 ∨ nr x 47 = 5) {old : List Nat} (y : (nr x 47 = 5 ∨ nr x 22 ≠ 0) ↔ old ≠ []) (c : old ≠ [] → Chained D V (nr x 21) old) (once : old.Nodup) (lt : ∀ c ∈ old, c < V.top) {s : Slot} (hs : (s.sector, s.at') = (nr x 19, nr x 20)) :
    ∃ o, Change.gone x (Change.tAB x) (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew)) = Change.fin o ∧ Says D data (Change.w4 [] 0) o (orders (remove D V s ((X.reverse.take (min 20 (nr x 49))).map (slotOf D)) old)) := by
  refine ⟨_, gone_eq _ _, ?_⟩
  have hr : remove D V s ((X.reverse.take (min 20 (nr x 49))).map (slotOf D)) old = [unknown D V, [(nr x 19, switched D (nr x 19, nr x 20) (((X.reverse.take (min 20 (nr x 49))).map (slotOf D)).filter (·.sector = nr x 19)) [0xE5])],
      table D V (old.map (·, 0)) ++ others D (nr x 19) ((X.reverse.take (min 20 (nr x 49))).map (slotOf D))] := by
    injection hs with h1 h2; rw [← h1, ← h2]; rfl
  have g47 : (Change.g x 47).toNat = nr x 47 := rfl; have g22 : (Change.g x 22).toNat = nr x 22 := rfl
  have B := zero_words W; have tp := W.top
  have yy : goes x = decide (old ≠ []) := by
    unfold goes; rw [Bool.eq_iff_iff, decide_eq_true_iff, ← y]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, u64_nat, g47, g22, UInt64.reduceToNat]; omega
  have n3 : (Change.g x 47 == 3) = false := by rw [Bool.eq_false_iff, ne_eq, beq_iff_eq, u64_nat, g47]; simp only [UInt64.reduceToNat]; omega
  rw [hr, orders_cons, orders_cons, orders_cons, show orders [] = [] from rfl, List.append_nil, if_neg (by simp : ¬ [(nr x 19, _)] = ([] : Writes))]
  refine Says.trans (o' := counted x) ?_ (.trans (o' := entried x (counted x)) ?_ ?_)
  · unfold counted; rw [bne, n3, Bool.not_false, Bool.true_and]; by_cases k : Change.known x (Change.ans x + 1024) = 1
    · rw [if_pos (by simpa using k), if_neg fun e => (unknown_none W F).1 e k]; exact (count_says W F _).trans (.flush _)
    · rw [if_neg (by simpa using k), if_pos ((unknown_none W F).2 k)]; exact .refl _
  · generalize counted x = o; unfold entried; rw [n3]; simp only [Bool.false_eq_true, if_false]
    obtain ⟨cl, e⟩ := entry_gone W F S h16 (Change.rcd o 2 (Change.g x 19) 0)
    rw [e]; exact Says.trans (.sector (nr_lt x 19) cl) (.flush _)
  · generalize entried x (counted x) = q
    generalize hO : others D (nr x 19) ((X.reverse.take (min 20 (nr x 49))).map (slotOf D)) = O
    have bs := fun r => before_says (data := data) W F S r; rw [hO] at bs
    unfold rest; dsimp only; rw [yy]
    by_cases o0 : old = []
    · subst o0
      have tn : table D V ([].map (·, 0)) = [] := (table_none rfl W.fits (by simp)).2 rfl
      rw [show decide (([] : List Nat) ≠ []) = false from rfl, tn, List.nil_append, (bs q).2, Bool.false_or]; simp only [Bool.false_eq_true, if_false]
      by_cases h : O = []
      · rw [if_pos h, if_neg (by simpa using h)]; have := (bs q).1; rw [h] at this; exact this
      · rw [if_neg h, if_pos (by simpa using h)]; exact (bs q).1.trans (.flush _)
    · have ne : table D V (old.map (·, 0)) ≠ [] := fun h => o0 (by have := (table_none rfl W.fits (fun y m => by obtain ⟨c, m', rfl⟩ := List.mem_map.1 m; exact lt c m')).1 h; simpa using this)
      have len := Fat.below 65536 old once fun a m => by have := lt a m; omega
      have K := old_words W 65536 old (Change.g x 21) _ _ (c o0) len B
      have T := table_says (data := data) W (fresh_free W K once lt) K q
      rw [show decide (old ≠ []) = true by simp [o0], Bool.true_or, if_neg fun h => ne (List.append_eq_nil_iff.1 h).1, wr_append, List.append_assoc]; simp only [if_true]
      exact T.trans ((bs _).1.trans (.flush _))
/-- **rename: the last round gives Lean's orders** -/
theorem gone_renames (W : View x n D V) (F : Four x D V) {X : List (Nat × Nat)} (S : Spots X (nr x 19, nr x 20) (min 20 (nr x 49)) (nr x 34) (nr x 54)) (h16 : nr x 20 < 16)
    (op : nr x 47 = 3) {a : Name} (al : a.length = 11) (ha : At x (Change.nam x).toNat a) {s : Slot} (hs : (s.sector, s.at') = (nr x 19, nr x 20)) (b : Buf) :
    let w := without D s ((X.reverse.take (min 20 (nr x 49))).map (slotOf D)) a
    ∃ o, Change.gone x (Change.tAB x) b = Change.fin o ∧ Says D data (Change.w4 [] 0) o (orders [w.1, w.2]) := by
  intro w; refine ⟨_, gone_eq _ _, ?_⟩
  have hr : w = ([(nr x 19, switched D (nr x 19, nr x 20) (((X.reverse.take (min 20 (nr x 49))).map (slotOf D)).filter (·.sector = nr x 19)) a)], others D (nr x 19) ((X.reverse.take (min 20 (nr x 49))).map (slotOf D))) := by
    injection hs with h1 h2; rw [← h1, ← h2]; rfl
  have g47 : (Change.g x 47).toNat = nr x 47 := rfl; have g20 : (Change.g x 20).toNat = nr x 20 := rfl
  have hx : x.length < 2 ^ 42 := by have := W.small; omega
  have hD := W.fits.full
  have n3 : (Change.g x 47 == 3) = true := by rw [beq_iff_eq, u64_nat, g47, op]; rfl
  have gf : goes x = false := by
    unfold goes; rw [Bool.eq_false_iff, ne_eq]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, u64_nat, g47, op, UInt64.reduceToNat]; omega
  have cf : counted x = Change.w4 [] 0 := by unfold counted; rw [bne, n3]; simp
  rw [hr, cf]; dsimp only; rw [orders_cons, orders_cons, show orders [] = [] from rfl, List.append_nil, if_neg (by simp : ¬ [(nr x 19, _)] = ([] : Writes))]
  refine Says.trans (o' := entried x (Change.w4 [] 0)) ?_ ?_
  · generalize Change.w4 [] 0 = o; unfold entried; rw [n3]; simp only [if_true]
    have K := (S.sectors hD (by omega)).1; dsimp only at K
    have pl : (patch (D (nr x 19)) (32 * nr x 20) a).length = 512 := by rw [patch_len (by rw [hD, al]; omega), hD]
    have cl : (switched D (nr x 19, nr x 20) (((X.reverse.take (min 20 (nr x 49))).map (slotOf D)).filter (·.sector = nr x 19)) a).length = 512 := kills_len _ _ pl fun q m => by have := (K q.at').1 ⟨q, m, rfl⟩; omega
    have hl : (if few x < Change.g x 20 then Change.g x 20 - few x else 0).toNat = nr x 20 - min 20 (nr x 49) := by rw [← few_nat]; exact sub_nat _ _
    have nz := nam_pos x
    have e := cut_eq hx (hD _) F.one cl (l := if few x < Change.g x 20 then Change.g x 20 - few x else 0) (e := Change.g x 20) (m := Change.nam x) (Change.rcd o 2 (Change.g x 19) 0) fun j hj => ?_
    · rw [e]; exact Says.trans (.sector (nr_lt x 19) cl) (.flush _)
    · rw [hl, g20]; unfold switched; rw [kills_when pl (by omega) K j hj]
      split
      · rfl
      · by_cases q : j / 32 = nr x 20 ∧ j % 32 < 11
        · rw [if_pos ⟨nz, q⟩]
          have := patch_in (b := D (nr x 19)) (new := a) (i := 32 * nr x 20) (j := j % 32) (by rw [hD, al]; omega) (by rw [al]; exact q.2)
          rw [show 32 * nr x 20 + j % 32 = j by omega] at this
          have m : (UInt64.ofNat (j % 32)).toNat = j % 32 := by rw [UInt64.toNat_ofNat']; omega
          have r := at_byte ha hx (UInt64.ofNat (j % 32)) (by rw [m, al]; exact q.2)
          rw [m] at r; exact this.trans r.symm
        · rw [if_neg fun r => q r.2, patch_get (by rw [hD, al]; omega) (by rw [al]; omega)]
  · generalize entried x (Change.w4 [] 0) = q
    generalize hO : others D (nr x 19) ((X.reverse.take (min 20 (nr x 49))).map (slotOf D)) = O
    have bs := before_says (data := data) W F S q; rw [hO] at bs
    unfold rest; dsimp only; rw [gf, bs.2, Bool.false_or]; simp only [Bool.false_eq_true, if_false]
    by_cases h : O = []
    · rw [if_pos h, if_neg (by simpa using h)]; have := bs.1; rw [h] at this; exact this
    · rw [if_neg h, if_pos (by simpa using h)]; exact bs.1.trans (.flush _)
end Files
