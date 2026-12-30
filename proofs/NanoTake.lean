-- SPDX-License-Identifier: GPL-2.0-only
import NanoGone
/-! # nano = Lean, 5: free clusters are taken, and the new entry -/
namespace Files
open Fat (At le Vol ok first)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {data : List UInt8}
/-! ## Free clusters -/
/-- the first `k` free clusters from `c` on -/
def frees (D : Disk) (V : Vol) (c k : Nat) : List Nat := ((List.range' c (V.top - c)).filter fun c => Fat.after D V c = 0).take k
theorem spare_frees (D : Disk) (V : Vol) (k : Nat) : spare D V k = frees D V 2 k := rfl
theorem frees_ge {c k a : Nat} (h : a ∈ frees D V c k) : c ≤ a ∧ a < V.top := by
  have := (List.mem_filter.1 (List.mem_of_mem_take h)).1; rw [List.mem_range'_1] at this; omega
theorem frees_step {c k : Nat} (h : c < V.top) : frees D V c (k + 1) = if Fat.after D V c = 0 then c :: frees D V (c + 1) k else frees D V (c + 1) (k + 1) := by
  unfold frees; rw [show V.top - c = (V.top - (c + 1)) + 1 by omega, List.range'_succ, List.filter_cons]; split
  · rename_i e; rw [if_pos (by simpa using e), List.take_succ_cons]
  · rename_i e; rw [if_neg (by simpa using e)]
/-- the words after new numbers: `8 * number + 5` -/
def wl (l : List (Nat × Nat)) (w : Nat → Nat) (d : Nat) : Nat := match l.find? (·.1 = d) with | some (_, a) => 8 * a + 5 | none => w d
theorem find_links {d : Nat} {l : List Nat} (h : d ∉ l) : (links l).find? (·.1 = d) = none := List.find?_eq_none.2 fun y m => by
  simp only [decide_eq_true_eq]; intro e; exact h (e ▸ links_fst l y m)
theorem links_has {d : Nat} : ∀ {l : List Nat}, d ∈ l → ∃ a, (links l).find? (·.1 = d) = some (d, a)
  | [c], h => by have : d = c := by simpa using h
                 subst this; exact ⟨_, by simp [links]; rfl⟩
  | c :: e :: t, h => by
    rw [links]; by_cases q : c = d
    · subst q; exact ⟨e, by simp⟩
    · rw [List.find?_cons_of_neg (by simpa using q)]; exact links_has (by simpa [Ne.symm q] using h)
/-- what the numbers 44 to 46 say -/
structure Took (x : List UInt8) (V : Vol) (b : Buf) (w : Nat → Nat) (n44 n45 n46 : Nat) : Prop where
  words : Words x V b w
  long : b.length = 64 + V.top
  got : nb b 44 = n44
  dir : nb b 45 = n45
  file : nb b 46 = n46
theorem bget_nb (b : Buf) (i : UInt64) : (bget b i).toNat = nb b i.toNat := rfl
theorem Took.set {b w p q r} (T : Took x V b w p q r) (t : V.top ≤ 65536) {c : UInt64} (h : c.toNat < V.top) (m : UInt64) : Took x V (bset b (64 + c) m) (fun d => if d = c.toNat then m.toNat else w d) p q r := by
  have e : (64 + c).toNat = 64 + c.toNat := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have k : ∀ i < 64, nb (bset b (64 + c) m) i = nb b i := fun i hi => by unfold bset nb; rw [e, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
  exact ⟨T.words.set t h m, by unfold bset; rw [List.length_set]; exact T.long, by rw [k _ (by decide)]; exact T.got, by rw [k _ (by decide)]; exact T.dir, by rw [k _ (by decide)]; exact T.file⟩
theorem Took.num {b w p q r} (T : Took x V b w p q r) {i : UInt64} (h : i = 44 ∨ i = 45 ∨ i = 46) (m : UInt64) : Took x V (bset b i m) w (if i = 44 then m.toNat else p) (if i = 45 then m.toNat else q) (if i = 46 then m.toNat else r) := by
  have i64 : i.toNat < 64 ∧ 44 ≤ i.toNat := by rcases h with h | h | h <;> subst h <;> decide
  have l := T.long
  have k : ∀ j, nb (bset b i m) j = if j = i.toNat then m.toNat else nb b j := fun j => by
    unfold bset nb; rw [List.getD_eq_getElem?_getD]; by_cases q : j = i.toNat
    · subst q; rw [List.getElem?_set_self (by omega), if_pos rfl]; rfl
    · rw [List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD, if_neg q]
  refine ⟨⟨by unfold bset; rw [List.length_set]; exact T.words.long, fun j a1 a2 a3 a4 => ?_, fun d hd => by rw [k, if_neg (by omega)]; exact T.words.word d hd⟩, by unfold bset; rw [List.length_set]; exact l, ?_, ?_, ?_⟩
  · rw [← T.words.same j a1 a2 a3 a4, u64_nat, bget_nb, bget_nb, k, if_neg]; intro e; rw [← u64_nat] at e; subst e; rcases h with h | h | h
    · exact a2 h
    · exact a3 h
    · exact a4 h
  · rw [k, T.got]; simp only [u64_nat i, UInt64.reduceToNat, eq_comm]
  · rw [k, T.dir]; simp only [u64_nat i, UInt64.reduceToNat, eq_comm]
  · rw [k, T.file]; simp only [u64_nat i, UInt64.reduceToNat, eq_comm]
theorem Took.same_words {b w w' p q r} (T : Took x V b w p q r) (h : ∀ d < V.top, w d = w' d) : Took x V b w' p q r := ⟨⟨T.words.long, T.words.same, fun c hc => by rw [T.words.word c hc, h c hc]⟩, T.long, T.got, T.dir, T.file⟩
/-- nano takes the free clusters as Lean does, and each points to the next. `p`: the one before, or 0 -/
theorem take_chain (W : View x n D V) (k : Nat) : ∀ (m c p : UInt64) (b : Buf) (w : Nat → Nat) (a s f : Nat), V.top ≤ c.toNat + k → Took x V b w a s f → 0 < c.toNat → a + m.toNat < 2 ^ 32 → (p ≠ 0 → p.toNat < c.toNat ∧ p.toNat < V.top ∧ w p.toNat = 8 * 0x0FFFFFFF + 5) →
    Took x V (Change.take k x (Change.tAB x) c m p 0 b) (wl (links ((if p = 0 then [] else [p.toNat]) ++ frees D V c.toNat m.toNat)) w) (a + (frees D V c.toNat m.toNat).length) s (if p = 0 then (frees D V c.toNat m.toNat).headD f else f) := by
  have tp := W.top
  -- no free cluster more: the words are right already
  have stop : ∀ (p : UInt64) (b : Buf) (w : Nat → Nat) (a s f : Nat), Took x V b w a s f → (p ≠ 0 → p.toNat < V.top ∧ w p.toNat = 8 * 0x0FFFFFFF + 5) → Took x V b (wl (links ((if p = 0 then [] else [p.toNat]) ++ [])) w) (a + ([] : List Nat).length) s (if p = 0 then ([] : List Nat).headD f else f) := by
    intro p b w a s f T h; by_cases e : p = 0
    · rw [if_pos e, if_pos e]; exact T
    · rw [if_neg e, if_neg e]; refine T.same_words fun d _ => ?_
      unfold wl; simp only [List.append_nil, links, List.find?_cons, List.find?_nil]
      by_cases q : p.toNat = d
      · subst q; simp only [decide_true]; exact (h e).2
      · simp only [q, decide_false]
  induction k with
  | zero =>
    intro m c p b w a s f h T _ _ hp
    have : frees D V c.toNat m.toNat = [] := by unfold frees; rw [show V.top - c.toNat = 0 by omega]; simp
    rw [this]; exact stop p b w a s f T fun e => ⟨(hp e).2.1, (hp e).2.2⟩
  | succ k ih =>
    intro m c p b w a s f h T c0 sm hp; unfold Change.take
    by_cases m0 : m = 0
    · rw [if_pos (by simpa using m0), m0]; exact stop p b w a s f T fun e => ⟨(hp e).2.1, (hp e).2.2⟩
    rw [if_neg (by simpa using m0)]
    have b9 : (bget b 9).toNat = V.top := by rw [T.words.same 9 (by decide) (by decide) (by decide) (by decide)]; exact W.below
    by_cases ct : c.toNat < V.top
    · rw [if_pos (by rw [Fat.lt', b9]; exact ct)]
      have mn : m.toNat ≠ 0 := fun e => m0 (by rw [u64_nat]; exact e)
      obtain ⟨m', hm⟩ : ∃ m', m.toNat = m' + 1 := ⟨m.toNat - 1, by omega⟩
      have m1 : (m - 1).toNat = m' := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega
      have c1 : (c + 1).toNat = c.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have nx := W.nx ct
      rw [hm, frees_step ct]
      by_cases fr : Fat.after D V c.toNat = 0
      · rw [if_pos (by rw [beq_iff_eq, u64_nat, nx, fr]; rfl), if_pos fr]; dsimp only
        have a1 : (bget b 44 + 1).toNat = a + 1 := by rw [UInt64.toNat_add, bget_nb]; have := T.got; simp only [UInt64.reduceToNat]; rw [this]; omega
        have T1 := (T.num (i := 44) (.inl rfl) (bget b 44 + 1)).set tp ct 0x7FFFFFFD
        rw [a1, if_pos rfl, if_neg (by decide), if_neg (by decide)] at T1
        have cn : c ≠ 0 := by rw [ne_eq, u64_nat]; simp only [UInt64.reduceToNat]; omega
        have ge : ∀ d ∈ frees D V (c.toNat + 1) m', c.toNat < d := fun d m => by have := frees_ge m; omega
        rw [if_neg (by decide)]; by_cases p0 : p = 0
        · rw [if_pos (by simpa using p0), if_pos p0, if_pos p0]
          have T2 := T1.num (i := 46) (.inr (.inr rfl)) c
          rw [if_neg (by decide), if_neg (by decide), if_pos rfl] at T2
          have R := ih (m - 1) (c + 1) c _ _ _ _ _ (by omega) T2 (by omega) (by rw [m1]; omega) fun _ => ⟨by omega, ct, by rw [if_pos rfl]; rfl⟩
          rw [if_neg cn, if_neg cn, m1, c1] at R
          rw [List.nil_append, List.headD_cons, List.length_cons, show a + ((frees D V (c.toNat + 1) m').length + 1) = a + 1 + (frees D V (c.toNat + 1) m').length by omega]
          refine R.same_words fun d _ => ?_
          rw [List.singleton_append]; unfold wl; by_cases q : d = c.toNat
          · subst q; obtain ⟨a, e⟩ := links_has (d := c.toNat) (l := c.toNat :: frees D V (c.toNat + 1) m') (by simp); rw [e]
          · cases e : (links (c.toNat :: frees D V (c.toNat + 1) m')).find? (·.1 = d) with
            | none => simp only [if_neg q]
            | some y => rfl
        · rw [if_neg (by simpa using p0), if_neg p0, if_neg p0]
          obtain ⟨p1, p2, p3⟩ := hp p0
          have T2 := T1.set tp p2 (8 * c + 5)
          have w8 : (8 * c + 5).toNat = 8 * c.toNat + 5 := by rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
          rw [w8] at T2
          have R := ih (m - 1) (c + 1) c _ _ _ _ _ (by omega) T2 (by omega) (by rw [m1]; omega) fun _ => ⟨by omega, ct, by rw [if_neg (by omega), if_pos rfl]; rfl⟩
          rw [if_neg cn, if_neg cn, m1, c1] at R
          rw [List.length_cons, show a + ((frees D V (c.toNat + 1) m').length + 1) = a + 1 + (frees D V (c.toNat + 1) m').length by omega]
          refine R.same_words fun d _ => ?_
          rw [List.singleton_append, List.singleton_append, links]; unfold wl; by_cases q : p.toNat = d
          · subst q; rw [List.find?_cons_of_pos (by simp), find_links (by simp only [List.mem_cons, not_or]; exact ⟨by omega, fun m => by have := ge _ m; omega⟩)]; simp only [if_true]
          · rw [List.find?_cons_of_neg (by simpa using q)]; by_cases r : d = c.toNat
            · subst r; obtain ⟨a, e⟩ := links_has (d := c.toNat) (l := c.toNat :: frees D V (c.toNat + 1) m') (by simp); rw [e]
            · cases e : (links (c.toNat :: frees D V (c.toNat + 1) m')).find? (·.1 = d) with
              | none => simp only [if_neg r, if_neg (Ne.symm q)]
              | some y => rfl
      · rw [if_neg (by rw [beq_iff_eq, u64_nat, nx]; exact fr), if_neg fr]
        have R := ih m (c + 1) p _ _ _ _ _ (by omega) T (by omega) sm fun e => ⟨by have := (hp e).1; omega, (hp e).2⟩
        rw [c1, hm] at R; exact R
    · rw [if_neg (by rw [Fat.lt', b9]; exact ct)]
      have : frees D V c.toNat m.toNat = [] := by unfold frees; rw [show V.top - c.toNat = 0 by omega]; simp
      rw [this]; exact stop p b w a s f T fun e => ⟨(hp e).2.1, (hp e).2.2⟩
/-- the same, and the first cluster is for the directory -/
theorem take_first (W : View x n D V) (k : Nat) : ∀ (m c : UInt64) (b : Buf) (w : Nat → Nat) (a s f : Nat), V.top ≤ c.toNat + k → Took x V b w a s f → 0 < c.toNat → 0 < m.toNat → a + m.toNat < 2 ^ 32 →
    let r := Change.take k x (Change.tAB x) c m 0 1 b
    match frees D V c.toNat m.toNat with
    | [] => Took x V r w a s f
    | g :: new => Took x V r (wl (links [g] ++ links new) w) (a + (new.length + 1)) g (new.headD f) := by
  have tp := W.top
  induction k with
  | zero =>
    intro m c b w a s f h T _ _ _ r
    have : frees D V c.toNat m.toNat = [] := by unfold frees; rw [show V.top - c.toNat = 0 by omega]; simp
    rw [this]; exact T
  | succ k ih =>
    intro m c b w a s f h T c0 m0 sm; dsimp only; unfold Change.take
    have e0 : (m == 0) = false := by rw [Bool.eq_false_iff, ne_eq, beq_iff_eq, u64_nat]; simp only [UInt64.reduceToNat]; omega
    rw [e0]; simp only [Bool.false_eq_true, if_false]
    have b9 : (bget b 9).toNat = V.top := by rw [T.words.same 9 (by decide) (by decide) (by decide) (by decide)]; exact W.below
    by_cases ct : c.toNat < V.top
    · rw [if_pos (by rw [Fat.lt', b9]; exact ct)]
      obtain ⟨m', hm⟩ : ∃ m', m.toNat = m' + 1 := ⟨m.toNat - 1, by omega⟩
      have m1 : (m - 1).toNat = m' := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega
      have c1 : (c + 1).toNat = c.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have nx := W.nx ct
      rw [hm, frees_step ct]
      by_cases fr : Fat.after D V c.toNat = 0
      · rw [if_pos fr, if_pos (by rw [beq_iff_eq, u64_nat, nx, fr]; rfl)]; dsimp only
        have a1 : (bget b 44 + 1).toNat = a + 1 := by rw [UInt64.toNat_add, bget_nb]; have := T.got; simp only [UInt64.reduceToNat]; rw [this]; omega
        have T0 := T.num (i := 44) (.inl rfl) (bget b 44 + 1)
        rw [a1, if_pos rfl, if_neg (by decide), if_neg (by decide)] at T0
        have T1 := (T0.set tp ct 0x7FFFFFFD).num (i := 45) (.inr (.inl rfl)) c
        rw [if_neg (by decide), if_pos rfl, if_neg (by decide)] at T1
        rw [beq_self_eq_true, if_pos rfl]
        have R := take_chain W k (m - 1) (c + 1) 0 _ _ _ _ _ (by omega) T1 (by omega) (by rw [m1]; omega) fun e => absurd rfl e
        rw [if_pos rfl, if_pos rfl, m1, c1, List.nil_append] at R
        rw [show a + ((frees D V (c.toNat + 1) m').length + 1) = a + 1 + (frees D V (c.toNat + 1) m').length by omega]
        refine R.same_words fun d _ => ?_
        have ge : c.toNat ∉ frees D V (c.toNat + 1) m' := fun m => by have := frees_ge m; omega
        rw [links]; unfold wl; rw [List.singleton_append]; by_cases q : c.toNat = d
        · subst q; rw [find_links ge, List.find?_cons_of_pos (by simp)]; simp only [if_true]; rfl
        · rw [List.find?_cons_of_neg (by simpa using q)]; cases (links (frees D V (c.toNat + 1) m')).find? (·.1 = d) with
          | none => simp only [if_neg (Ne.symm q)]
          | some y => rfl
      · rw [if_neg fr, if_neg (by rw [beq_iff_eq, u64_nat, nx]; exact fr)]
        have R := ih m (c + 1) _ _ _ _ _ (by omega) T (by omega) m0 sm
        dsimp only at R; rw [c1, hm] at R; exact R
    · rw [if_neg (by rw [Fat.lt', b9]; exact ct)]
      have : frees D V c.toNat m.toNat = [] := by unfold frees; rw [show V.top - c.toNat = 0 by omega]; simp
      rw [this]; exact T
theorem Took.zero (W : View x n D V) : Took x V (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew)) (fun _ => 0) (nr x 44) (nr x 45) (nr x 46) := by
  have B := zero_words W; have t := W.below; have := W.top; unfold nr at t
  have z : Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew) = Change.nums 64 x 0 bnew ++ List.replicate V.top 0 := by rw [zeros_eq _ _ _ (by omega), t]
  refine ⟨B, by rw [z, List.length_append, nums_len, List.length_replicate], ?_, ?_, ?_⟩
  · have := nums_get x (List.replicate V.top 0) 44 (by decide); rw [z]; exact congrArg UInt64.toNat this
  · have := nums_get x (List.replicate V.top 0) 45 (by decide); rw [z]; exact congrArg UInt64.toNat this
  · have := nums_get x (List.replicate V.top 0) 46 (by decide); rw [z]; exact congrArg UInt64.toNat this
/-! ## The entry -/
/-- the buffer with 32 bytes behind the words -/
structure Entry (x : List UInt8) (V : Vol) (b : Buf) (w : Nat → Nat) (n45 : Nat) (e : List UInt8) : Prop where
  words : Words x V b w
  dir : nb b 45 = n45
  len : e.length = 32
  bytes : ∀ i < 32, (b.getD (64 + V.top + i) 0).toUInt8 = e.getD i 0
theorem ebytes_eq (n : Nat) : ∀ (w p i c z : UInt64) (b : Buf), Change.ebytes n x w p i c z b = b ++ (List.range n).map fun j => Change.ebyte x w p (i + .ofNat j) c z &&& 255 := by
  induction n with
  | zero => intro w p i c z b; simp [Change.ebytes]
  | succ n ih =>
    intro w p i c z b; rw [Change.ebytes, ih, List.range_succ_eq_map, List.map_cons, List.map_map]; unfold bpush; rw [List.append_assoc, List.singleton_append]; congr 2
    · simp
    · congr 1; funext j; simp only [Function.comp]; congr 2; rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.1; simp; omega
theorem Took.entry {b w p q r} (T : Took x V b w p q r) {m a c z : UInt64} {e : List UInt8} (l : e.length = 32) (h : ∀ i : UInt64, i.toNat < 32 → (Change.ebyte x m a i c z).toUInt8 = e.getD i.toNat 0) : Entry x V (Change.ebytes 32 x m a 0 c z b) w q e := by
  have T' := T; have L := T.long; rw [ebytes_eq]
  have k : ∀ i < 64 + V.top, ∀ s : Buf, (b ++ s).getD i 0 = b.getD i 0 := fun i hi s => by rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
  refine ⟨⟨by rw [List.length_append]; omega, fun i a1 a2 a3 a4 => ?_, fun d hd => ?_⟩, ?_, l, fun i hi => ?_⟩
  · rw [← T.words.same i a1 a2 a3 a4]; unfold bget; rw [k _ (by omega)]
  · rw [← T.words.word d hd]; unfold nb; rw [k _ (by omega)]
  · rw [← T.dir]; unfold nb; rw [k _ (by omega)]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), L, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some]
    have q : (0 + UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_add, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
    have := h (0 + UInt64.ofNat i) (by rw [q]; exact hi); rw [q] at this; rw [← this]
    apply UInt8.toNat_inj.1; simp only [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.reduceToNat]
    rw [show 255 = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
/-- the bytes of an entry with a new cluster and size -/
theorem points_get {e : List UInt8} (h : e.length = 32) (c z : Nat) (j : Nat) : (points e c z).getD j 0 =
    if 20 ≤ j ∧ j < 22 then .ofNat (c / 65536 / 256 ^ (j - 20)) else if 26 ≤ j ∧ j < 28 then .ofNat (c / 256 ^ (j - 26)) else if 28 ≤ j ∧ j < 32 then .ofNat (z / 256 ^ (j - 28)) else e.getD j 0 := by
  have a : (patch e 20 (num 2 (c / 65536))).length = 32 := by rw [patch_len (by rw [num_len]; omega)]; exact h
  have b : (patch (patch e 20 (num 2 (c / 65536))) 26 (num 2 c)).length = 32 := by rw [patch_len (by rw [num_len]; omega)]; exact a
  unfold points
  by_cases j3 : 28 ≤ j ∧ j < 32
  · have := patch_in (b := patch (patch e 20 (num 2 (c / 65536))) 26 (num 2 c)) (new := num 4 z) (i := 28) (j := j - 28) (by rw [num_len]; omega) (by rw [num_len]; omega)
    rw [show 28 + (j - 28) = j by omega] at this
    rw [if_neg (by omega), if_neg (by omega), if_pos j3, this, num_byte _ _ _ (by omega)]
  rw [patch_get (by rw [num_len]; omega) (by rw [num_len]; omega)]
  by_cases j2 : 26 ≤ j ∧ j < 28
  · have := patch_in (b := patch e 20 (num 2 (c / 65536))) (new := num 2 c) (i := 26) (j := j - 26) (by rw [num_len]; omega) (by rw [num_len]; omega)
    rw [show 26 + (j - 26) = j by omega] at this
    rw [if_neg (by omega), if_pos j2, this, num_byte _ _ _ (by omega)]
  rw [patch_get (by rw [num_len]; omega) (by rw [num_len]; omega)]
  by_cases j1 : 20 ≤ j ∧ j < 22
  · have := patch_in (b := e) (new := num 2 (c / 65536)) (i := 20) (j := j - 20) (by rw [num_len]; omega) (by rw [num_len]; omega)
    rw [show 20 + (j - 20) = j by omega] at this
    rw [if_pos j1, this, num_byte _ _ _ (by omega)]
  rw [patch_get (by rw [num_len]; omega) (by rw [num_len]; omega), if_neg j1, if_neg j2, if_neg j3]
theorem shr_byte (a : UInt64) : (a >>> 8).toUInt8 = .ofNat (a.toNat / 256 ^ 1) ∧ (a >>> 16).toUInt8 = .ofNat (a.toNat / 256 ^ 2) ∧ (a >>> 24).toUInt8 = .ofNat (a.toNat / 256 ^ 3) ∧ a.toUInt8 = .ofNat (a.toNat / 256 ^ 0) := by
  obtain ⟨a, b, c⟩ := shr8 a; exact ⟨a, b, c, by rw [low8]; simp⟩
theorem ebyte_eq {w p i c z : UInt64} {e : List UInt8} (l : e.length = 32) (hi : i.toNat < 32) (h : ¬ (20 ≤ i.toNat ∧ i.toNat < 22) → ¬ (26 ≤ i.toNat) → (if w == 0 || i < 11 then rd x (p + i) else if i == 11 then w else if i == 16 || i == 18 || i == 24 then 0x21 else 0).toUInt8 = e.getD i.toNat 0) :
    (Change.ebyte x w p i c z).toUInt8 = (points e c.toNat z.toNat).getD i.toNat 0 := by
  rw [points_get l]; obtain ⟨c1, c2, c3, c4⟩ := shr_byte c; obtain ⟨z1, z2, z3, z4⟩ := shr_byte z
  have f : ∀ k : UInt64, k.toNat < 32 → (i == k) = decide (i.toNat = k.toNat) := fun k _ => Fat.eq' i k
  unfold Change.ebyte
  by_cases a1 : i.toNat = 20
  · rw [show i = 20 from (u64_nat _ _).2 a1]; simpa using c2
  by_cases a2 : i.toNat = 21
  · rw [show i = 21 from (u64_nat _ _).2 a2]; simp only [show ((21 : UInt64) == 20) = false from rfl, beq_self_eq_true, Bool.false_eq_true, if_false, if_true, c3]; simp [Nat.div_div_eq_div_mul]
  by_cases a3 : i.toNat = 26
  · rw [show i = 26 from (u64_nat _ _).2 a3]; simpa using c4
  by_cases a4 : i.toNat = 27
  · rw [show i = 27 from (u64_nat _ _).2 a4]; simpa using c1
  by_cases a5 : i.toNat = 28
  · rw [show i = 28 from (u64_nat _ _).2 a5]; simpa using z4
  by_cases a6 : i.toNat = 29
  · rw [show i = 29 from (u64_nat _ _).2 a6]; simpa using z1
  by_cases a7 : i.toNat = 30
  · rw [show i = 30 from (u64_nat _ _).2 a7]; simpa using z2
  by_cases a8 : i.toNat = 31
  · rw [show i = 31 from (u64_nat _ _).2 a8]; simpa using z3
  have R : (if 20 ≤ i.toNat ∧ i.toNat < 22 then UInt8.ofNat (c.toNat / 65536 / 256 ^ (i.toNat - 20)) else if 26 ≤ i.toNat ∧ i.toNat < 28 then .ofNat (c.toNat / 256 ^ (i.toNat - 26)) else if 28 ≤ i.toNat ∧ i.toNat < 32 then .ofNat (z.toNat / 256 ^ (i.toNat - 28)) else e.getD i.toNat 0) = e.getD i.toNat 0 := by
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [R, ← h (by omega) (by omega)]
  simp only [f 20 (by decide), f 21 (by decide), f 26 (by decide), f 27 (by decide), f 28 (by decide), f 29 (by decide), f 30 (by decide), f 31 (by decide), UInt64.reduceToNat, a1, a2, a3, a4, a5, a6, a7, a8, decide_false, Bool.false_eq_true, if_false]
end Files
