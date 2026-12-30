-- uses: EreText
/-! ## The patterns that have been read
They stand behind the cells: a 0, then for each pattern its numbers, its text and the two lengths. -/
/-! ### No 0 byte comes in -/
theorem back_zero {g l b r} (h : back g l = some (b, r)) (z : 0 ∉ l) : b ≠ 0 ∧ 0 ∉ r := by
  refine ⟨?_, by obtain ⟨p, hp⟩ := back_part h; intro q; exact z (by rw [hp]; simp [q])⟩
  rw [back.eq_def] at h
  cases o : octal l with
  | some p => rw [o] at h; simp only [Option.some.injEq] at h; subst h; exact (octal_le o).2
  | none =>
    rw [o] at h; cases l with
    | nil => cases h
    | cons d l =>
      simp only at h; split at h
      · cases h; intro q; exact z (by simp [q])
      · cases q : slash d with
        | none => rw [q] at h; cases h
        | some => rw [q] at h; cases h; exact slash_ne q
theorem plain_zero {b : UInt8} (h : b ≠ 0) : 0 ∉ plain b ∧ 0 ∉ inSed b := by
  refine ⟨?_, ?_⟩
  · rw [plain]; split <;> simp [Ne.symm h]
  · rw [inSed]; split; decide; split; decide; simp [Ne.symm h]
theorem inSet_zero (n : Nat) : ∀ a sp l sps w r, inSet n a sp l = some (sps, w, r) → 0 ∉ l → 0 ∉ w := by
  induction n with
  | zero => intro a sp l sps w r h; cases l <;> cases h
  | succ n ih =>
    intro a sp l sps w r h z
    cases l with
    | nil => rw [inSet_nil] at h; cases h
    | cons c l =>
      have zl : 0 ∉ l := fun q => z (by simp [q])
      have zc : c ≠ 0 := fun q => z (by simp [q])
      have pre : ∀ (v : Bytes) (a sp l'), 0 ∉ v → 0 ∉ l' → before' v (inSet n a sp l') = some (sps, w, r) → 0 ∉ w := by
        intro v a sp l' z1 z2 h
        cases o : inSet n a sp l' with
        | none => rw [o] at h; cases h
        | some x =>
          obtain ⟨x1, x2, x3⟩ := x; rw [o] at h; cases h
          have := ih _ _ _ _ _ _ o z2; simp [z1, this]
      rw [inSet_cons] at h
      split at h
      · cases hb : back true l with
        | none => rw [hb] at h; cases h
        | some p =>
          obtain ⟨b, r'⟩ := p; rw [hb, Option.bind_some] at h; dsimp only at h; rw [quotedIn] at h
          obtain ⟨b0, r0⟩ := back_zero hb zl
          split at h
          · split at h
            · cases h
            · exact pre [] _ _ _ (by simp) r0 (by rw [before_nil]; exact h)
          · split at h
            · cases h
            · exact pre _ _ _ _ (plain_zero b0).2 r0 h
      · split at h
        · cases l with
          | nil => cases h
          | cons d l =>
            have z2 : 0 ∉ l := fun q => zl (by simp [q])
            have zd : d ≠ 0 := fun q => zl (by simp [q])
            refine pre _ _ _ _ ?_ (fun q => z2 (List.mem_of_mem_drop q)) h
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            rintro ((q | q) | q)
            · rcases q with q | q; exact absurd q (by decide); exact zd q.symm
            · exact z2 ((List.takeWhile_sublist _).subset q)
            · exact absurd q (by decide)
        · split at h
          · cases h; simp
          · exact pre _ _ _ _ (by simp [Ne.symm zc]) zl h
theorem ite_zero {c : Prop} [Decidable c] {a b : Bytes} (x : 0 ∉ a) (y : 0 ∉ b) : 0 ∉ if c then a else b := by split <;> assumption
theorem setText_zero (no sp) {w : Bytes} (z : 0 ∉ w) : 0 ∉ setText no sp w := by
  rw [setText]; dsimp only
  refine ite_zero (ite_zero (ite_zero (by decide +kernel) (by decide +kernel)) (by decide +kernel)) ?_
  intro q
  rcases List.mem_append.1 q with q | q
  · rcases List.mem_append.1 q with q | q
    · rcases List.mem_append.1 q with q | q
      · rcases List.mem_append.1 q with q | q
        · cases no <;> revert q <;> decide +kernel
        · exact ite_zero (c := sp.contains 93 = true) (a := [93]) (b := []) (by decide) (by decide) ((List.mem_append.1 q).resolve_right z)
      · exact ite_zero (by decide) (by decide) q
    · exact ite_zero (by decide) (by decide) q
  · revert q; decide
theorem ereText_zero (n : Nat) : ∀ l T, ereText n l = some T → 0 ∉ l → 0 ∉ T := by
  induction n with
  | zero => intro l T h; cases l <;> cases h
  | succ n ih =>
    intro l T h z
    cases l with
    | nil => cases h; simp
    | cons c l =>
      have zl : 0 ∉ l := fun q => z (by simp [q])
      have zc : c ≠ 0 := fun q => z (by simp [q])
      have pre : ∀ (v l' : Bytes), 0 ∉ v → 0 ∉ l' → (ereText n l').map (v ++ ·) = some T → 0 ∉ T := by
        intro v l' z1 z2 h
        cases o : ereText n l' with
        | none => rw [o] at h; cases h
        | some x => rw [o] at h; cases h; simp [z1, ih _ _ o z2]
      rw [ereText_cons] at h
      split at h
      · cases hb : back false l with
        | none => rw [hb] at h; cases h
        | some p => obtain ⟨b, r⟩ := p; rw [hb, Option.bind_some] at h; obtain ⟨b0, r0⟩ := back_zero hb zl; exact pre _ _ (plain_zero b0).1 r0 h
      · split at h
        · cases o : inSet (l.length + 1) 0 [] (if l.head? = some 94 then l.tail else l) with
          | none => rw [o] at h; cases h
          | some x =>
            obtain ⟨sp, w, r⟩ := x; rw [o] at h
            have z3 : 0 ∉ (if l.head? = some 94 then l.tail else l) := by split; exact fun q => zl (List.mem_of_mem_tail q); exact zl
            obtain ⟨p, h1, _⟩ := inSet_le _ _ _ _ _ _ _ o
            exact pre _ _ (setText_zero _ _ (inSet_zero _ _ _ _ _ _ _ o z3)) (fun q => z3 (by rw [h1]; simp [q])) h
        · exact pre [c] l (by simp [Ne.symm zc]) zl h
/-! ### What stands in v -/
def bytes' (l : Bytes) : Buf := l.map UInt8.toUInt64
/-- the numbers lg are the pattern of the text s; the marks of an earlier search may still be in them -/
def IsFor (s : Bytes) (p : Pat) (lg : Buf) : Prop := awkPattern s = some p ∧ lg.length ≤ 65536 ∧ ∃ t, Code t lg ∧ t.clean = p.build.clean
inductive Entries : Buf → Prop
  | nil : Entries []
  | snoc {r lg s p} : Entries r → IsFor s p lg → s.length < 2 ^ 32 → Entries (r ++ (lg ++ bytes' s ++ [UInt64.ofNat s.length, UInt64.ofNat lg.length]))
/-- behind the first n numbers stand a 0 and the patterns -/
def Cached (n : Nat) (v : Buf) : Prop := ∃ w r, v = w ++ 0 :: r ∧ w.length = n ∧ Entries r
/-- the numbers of the pattern p end before z; they may be replaced by the same with other marks -/
def Slot (n : Nat) (v : Buf) (z : UInt64) (s : Bytes) (p : Pat) : Prop :=
  ∃ pre lg post, v = pre ++ (lg ++ post) ∧ z.toNat = pre.length + lg.length ∧ n < pre.length ∧ IsFor s p lg ∧
    ∀ lg', IsFor s p lg' → lg'.length = lg.length → Cached n (pre ++ (lg' ++ post))
theorem IsFor.pos {s p lg} (h : IsFor s p lg) : 0 < lg.length := by
  obtain ⟨_, _, t, c, _⟩ := h
  cases t <;> simp only [Code] at c
  · rw [c]; decide
  · rw [c]; decide
  · rcases c with ⟨_, h, _⟩ | ⟨w, _, h, _⟩ <;> rw [h] <;> simp
  · obtain ⟨_, h, _⟩ := c; rw [h]; simp
  · rw [c.2]; simp
  all_goals first | (obtain ⟨_, _, _, h, _⟩ := c; rw [h]; simp; omega) | (obtain ⟨_, h, _⟩ := c; rw [h]; simp)
theorem sameAt_eq (n : Nat) : ∀ (h : Buf) (i e : UInt64) (l : Bytes) (v : Buf) (j : UInt64) (k : Bytes) (pre post : Buf), Str h i e l → l.length < n → v = pre ++ (bytes' k ++ post) → j.toNat = pre.length → k.length = l.length → v.length < 2 ^ 60 →
    (sameAt n h i e v j == 1) = decide (l = k) := by
  induction n with
  | zero => intro h i e l v j k pre post _ h; omega
  | succ n ih =>
    intro h i e l v j k pre post s hn hv hj hk hl
    rw [sameAt]
    cases l with
    | nil => rw [if_neg s.nil.2]; have : k = [] := List.length_eq_zero_iff.1 hk; subst this; simp
    | cons c l =>
      obtain ⟨c1, c2, c3, _⟩ := s.cons
      cases k with
      | nil => simp at hk
      | cons d k =>
        have g : bget v j = d.toUInt64 := bget_at pre _ (bytes' k ++ post) (by rw [hv]; rfl) hj
        rw [if_pos c1, c2, g]
        have : (c.toUInt64 == d.toUInt64) = decide (c = d) := by rw [Bool.eq_iff_iff]; simp [u64_eq]
        rw [this]
        by_cases q : c = d
        · subst q
          have jl : (j + 1).toNat = pre.length + 1 := by rw [add_nat _ _ (by have := congrArg List.length hv; simp [bytes'] at this; simp only [UInt64.reduceToNat]; omega), hj]; rfl
          rw [if_pos (by simp), ih h (i + 1) e l v (j + 1) k (pre ++ [c.toUInt64]) post c3 (by simpa using hn) (by rw [hv]; simp [bytes']) (by simp [jl]) (by simpa using hk) hl]; simp
        · rw [if_neg (by simpa using q)]; simp [q]
theorem findPat_eq {h : Buf} {i e : UInt64} {s : Bytes} (st : Str h i e s) (hs : h.length < 2 ^ 32) {n0 : Nat} {w : Buf} (hw : w.length = n0) {r : Buf} (en : Entries r) : ∀ (n : Nat) (rest : Buf) (p : UInt64) (v : Buf), v = w ++ 0 :: (r ++ rest) → p.toNat = w.length + 1 + r.length → r.length < n → v.length < 2 ^ 40 →
    (∀ r' : Buf, Entries r' → Entries (r' ++ rest)) →
    findPat n h i e v p = 0 ∨ findPat n h i e v p ≠ 0 ∧ ∃ q, Slot n0 v (findPat n h i e v p) s q := by
  have sl := st.len; have sl' := st.le
  induction en with
  | nil =>
    intro n rest p v hv hp hn hl hr
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    left; rw [findPat]
    have p1 : (p - 1).toNat = w.length := by rw [sub_nat _ _ (by simp at hp ⊢; omega), hp]; simp
    rw [bget_at w 0 rest (by rw [hv]; rfl) p1, if_pos (by rfl)]
  | @snoc r lg s' p' er hf hs' ih =>
    intro n rest p v hv hp hn hl hr
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have lv := congrArg List.length hv
    have lb : (bytes' s').length = s'.length := List.length_map ..
    simp only [List.length_append, List.length_cons, List.length_nil, lb] at lv hp hn
    have pl := hf.pos; have pm := hf.2.1
    have n1 : (UInt64.ofNat s'.length).toNat = s'.length := UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
    have n2 : (UInt64.ofNat lg.length).toNat = lg.length := UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
    have p1 : (p - 1).toNat = w.length + 1 + r.length + lg.length + s'.length + 1 := by rw [sub_nat _ _ (by simp only [UInt64.reduceToNat]; omega), hp]; simp only [UInt64.reduceToNat]; omega
    have p2 : (p - 2).toNat = w.length + 1 + r.length + lg.length + s'.length := by rw [sub_nat _ _ (by simp only [UInt64.reduceToNat]; omega), hp]; simp only [UInt64.reduceToNat]; omega
    rw [findPat]
    rw [bget_at (w ++ 0 :: (r ++ lg ++ bytes' s' ++ [UInt64.ofNat s'.length])) (UInt64.ofNat lg.length) rest (by rw [hv]; simp) (by rw [p1]; simp [lb]; omega),
      bget_at (w ++ 0 :: (r ++ lg ++ bytes' s')) (UInt64.ofNat s'.length) (UInt64.ofNat lg.length :: rest) (by rw [hv]; simp) (by rw [p2]; simp [lb]; omega)]
    have hz : (p - 2 - UInt64.ofNat s'.length).toNat = w.length + 1 + r.length + lg.length := by rw [sub_nat _ _ (by omega), p2, n1]; omega
    generalize p - 2 - UInt64.ofNat s'.length = z at hz ⊢
    rw [if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj, n2]; simp only [UInt64.reduceToNat]; omega)]
    by_cases q : (UInt64.ofNat s'.length == e - i && sameAt 1099511627776 h i e v z == 1) = true
    · rw [if_pos q]; right
      have es : s' = s := by
        rw [Bool.and_eq_true] at q
        have ls : s'.length = s.length := by have := congrArg UInt64.toNat (eq_of_beq q.1); rw [n1, sl] at this; exact this
        obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
        rw [hN, sameAt_eq N h i e s v z s' (w ++ 0 :: (r ++ lg)) ([UInt64.ofNat s'.length, UInt64.ofNat lg.length] ++ rest) st (by omega) (by rw [hv]; simp) (by simp only [List.length_append, List.length_cons]; omega) ls (by omega)] at q
        exact (of_decide_eq_true q.2).symm
      subst es
      refine ⟨fun z0 => by rw [z0] at hz; simp only [UInt64.reduceToNat] at hz; omega, p', w ++ 0 :: r, lg, bytes' s' ++ [UInt64.ofNat s'.length, UInt64.ofNat lg.length] ++ rest, by rw [hv]; simp, by simp only [List.length_append, List.length_cons]; omega, by simp only [List.length_append, List.length_cons]; omega, hf, ?_⟩
      intro lg' f' l'
      refine ⟨w, _, by simp only [List.append_assoc, List.cons_append]; rfl, hw, ?_⟩
      have := hr _ (.snoc er f' hs')
      rw [l'] at this; simpa using this
    · rw [if_neg q]
      refine ih n (lg ++ bytes' s' ++ [UInt64.ofNat s'.length, UInt64.ofNat lg.length] ++ rest) (z - UInt64.ofNat lg.length) v (by rw [hv]; simp) (by rw [sub_nat _ _ (by omega), n2, hz]; omega) (by omega) hl ?_
      intro r' e'
      have := hr _ (.snoc e' hf hs'); simpa using this
theorem addText_eq (n : Nat) : ∀ (h : Buf) (i e : UInt64) (l : Bytes) (v : Buf), Str h i e l → l.length < n → addText n h i e v = v ++ bytes' l := by
  induction n with
  | zero => intro h i e l v _ h; omega
  | succ n ih =>
    intro h i e l v s hn
    rw [addText]
    cases l with
    | nil => rw [if_neg s.nil.2]; simp [bytes']
    | cons c l => obtain ⟨c1, c2, c3, _⟩ := s.cons; rw [if_pos c1, ih h (i + 1) e l _ c3 (by simpa using hn), c2]; simp [bytes', bpush]
theorem Str.seg {h : Buf} {i e : UInt64} {l : Bytes} (s : Str h i e l) (hh : h.length < 2 ^ 32) : Seg (bytesOf h) i e l := by
  have sl := s.le
  have hb : (bytesOf h).length = h.length := List.length_map ..
  refine ⟨by omega, ?_, s.1, by omega⟩
  apply List.ext_getElem? ; intro k
  rw [List.getElem?_drop, List.getElem?_append]
  split
  · rename_i q
    have := s.2.2 k q
    rw [bytesOf, List.getElem?_map, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem q, Option.map_some]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    rw [this]; simp
  · rw [List.getElem?_drop]; congr 1; omega
structure Compiled (n : Nat) (s : Bytes) (h v : Buf) (t m : UInt64) (r : Comp) : Prop where
  small : r.ok = 0 ∨ r.ok = 1 ∨ r.ok = 3
  keep : Keep h r.h t.toNat m.toNat
  size : r.ok ≠ 0 → r.v.length < 2 ^ 22
  refused : r.ok = 0 → awkPattern s = none
  cached : r.ok ≠ 0 → Cached n r.v ∧ v <+: r.v
  fine : r.ok = 1 → ∃ p, awkPattern s = some p ∧ Slot n r.v r.z s p
theorem Cached.set {n v} (c : Cached n v) (i k : UInt64) (hi : i.toNat < n) : Cached n (bset v i k) := by
  obtain ⟨w, r, rfl, rfl, e⟩ := c
  exact ⟨w.set i.toNat k, r, by unfold bset; rw [List.set_append_left _ _ hi], by simp, e⟩
theorem Cached.size {n v} (c : Cached n v) : n < v.length := by obtain ⟨w, r, rfl, rfl, _⟩ := c; simp
theorem compile_eq {i e t m : UInt64} {h v : Buf} {n : Nat} {s : Bytes} (st : Str h i e s) (he : e.toNat ≤ t.toNat) (t0 : 0 < t.toNat) (tm : t.toNat ≤ m.toNat) (mh : m.toNat ≤ h.length) (hl : h.length = 2000000) (cv : Cached n v) (vl : v.length < 2 ^ 22) :
    Compiled n s h v t m (compile i e t m h v) := by
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  have sl := st.le
  have bs : (bsize v).toNat = v.length := size_at v (by omega)
  rw [compile]; dsimp only; rw [hN]
  have fp : findPat N h i e v (bsize v) = 0 ∨ findPat N h i e v (bsize v) ≠ 0 ∧ ∃ q, Slot n v (findPat N h i e v (bsize v)) s q := by
    obtain ⟨w, r, rfl, hw, en⟩ := cv
    have lv : (w ++ 0 :: r).length = w.length + 1 + r.length := by simp only [List.length_append, List.length_cons]; omega
    exact findPat_eq st (by omega) hw en N [] _ _ (by simp) (by rw [bs, lv]) (by omega) (by omega) (fun r' e => by simpa using e)
  generalize findPat N h i e v (bsize v) = z at fp ⊢
  rcases fp with rfl | ⟨z0, p, sp⟩
  rotate_left
  · rw [if_pos (by simpa using z0)]
    exact ⟨.inr (.inl rfl), Keep.refl _ _ _, fun _ => vl, fun r => absurd (show (1 : UInt64) = 0 from r) (by decide), fun _ => ⟨cv, List.prefix_refl _⟩, fun _ => ⟨p, by obtain ⟨_, _, _, _, _, _, h, _⟩ := sp; exact h.1, sp⟩⟩
  rw [if_neg (by decide)]
  obtain ⟨j1, j2⟩ := charNext_eq 0 s N i st (by omega)
  rw [show (0 : UInt8).toUInt64 = 0 from rfl] at j1 j2
  by_cases z0 : 0 ∈ s
  · have : charNext N h 0 i e < e := j2.pos_iff.2 (fun q => by
      have := List.takeWhile_append_dropWhile (p := (fun x : UInt8 => decide (x ≠ 0))) (l := s)
      rw [q, List.append_nil] at this; rw [← this] at z0
      have := List.all_eq_true.1 (List.all_takeWhile (p := (fun x : UInt8 => decide (x ≠ 0))) (l := s)) 0 z0; simp at this)
    rw [if_pos this]
    exact ⟨.inl rfl, Keep.refl _ _ _, fun _ => vl, fun _ => by rw [awkPattern, if_pos z0], fun _ => ⟨cv, List.prefix_refl _⟩, fun r => absurd (show (0 : UInt64) = 1 from r) (by decide)⟩
  have : ¬ charNext N h 0 i e < e := fun q => by
    obtain ⟨c, l, hc⟩ := List.exists_cons_of_ne_nil (j2.pos_iff.1 q)
    have h1 := List.head?_dropWhile_not (p := (fun x : UInt8 => decide (x ≠ 0))) s
    rw [hc] at h1; simp at h1
    exact z0 ((List.dropWhile_sublist _).subset (by rw [hc, h1]; simp))
  rw [if_neg this]
  obtain ⟨w, wr⟩ := ereAt_eq (s.length + 1) N i e t m h s st z0 (by omega) (by omega) he tm mh (by omega)
  generalize ereAt N i e t m h = r at w wr ⊢
  by_cases ok : r.ok = 1
  rotate_left
  · rw [if_pos (by simpa using ok)]
    refine ⟨w.small, w.keep, fun _ => vl, fun q => ?_, fun _ => ⟨cv, List.prefix_refl _⟩, fun q => absurd q ok⟩
    have := w.refused q
    rw [awkPattern, if_neg z0]
    cases o : ereText (s.length + 1) s with
    | none => rfl
    | some T => rw [o] at this; cases this
  rw [if_neg (by simpa using ok)]
  obtain ⟨sps, T, l0, o1, o2, _, _⟩ := w.fine ok
  have wr := wr ok
  have o1 : ereText (s.length + 1) s = some T := by
    cases o : ereText (s.length + 1) s with
    | none => rw [o] at o1; cases o1
    | some T' => rw [o] at o1; cases o1; rfl
  have T0 := ereText_zero _ _ _ o1 z0
  have ul := w.up; have kl := w.keep.1
  by_cases big : 1500000 < bsize v
  · rw [if_pos big]
    exact ⟨.inr (.inr rfl), w.keep, fun _ => vl, fun r => absurd (show (3 : UInt64) = 0 from r) (by decide), fun _ => ⟨cv, List.prefix_refl _⟩, fun r => absurd (show (3 : UInt64) = 1 from r) (by decide)⟩
  rw [if_neg big]
  rw [lt64, bs] at big; simp only [UInt64.reduceToNat] at big
  have k1 := bset_keep r.h r.t 0
  have k2 : Keep h (bset r.h r.t 0) t.toNat m.toNat := (w.keep.trans k1).wide _ _ (by omega) (by omega)
  have o3 := k1.str o2 (.inl (Nat.le_refl _))
  have g0 := bset_get r.h r.t 0 (by omega)
  have st' := k2.str st (.inl he)
  generalize bset r.h r.t 0 = h1 at k2 o3 g0 st' ⊢
  have hl1 : h1.length = 2000000 := k2.1.trans hl
  have hb1 : (bytesOf h1).length = 2000000 := (List.length_map ..).trans hl1
  have tl := o3.le
  have w1 : Within (bytesOf h1) t r.t T [] := ⟨o3.seg (by omega), ⟨r.t, Seg.none (by omega) (by omega), by rw [← low8_eq, low8, g0]; rfl⟩, by simpa using T0, t0⟩
  have b0 : (bsize v + 65536).toNat = v.length + 65536 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega), bs]; rfl
  rw [readsIn_eq hl1]
  obtain ⟨F, hF, f1, f2⟩ : ∃ n, 2000000 = n ∧ T.length < n ∧ n = 2000000 := ⟨_, rfl, by omega, rfl⟩
  rw [hF]
  have rd := reads_eq (M := 2 ^ 57) (z := bsize v + 65536) (by omega) true false .extended F (T.length + 1) 0 2 t (bsize v + 1) (bsize v + 2) 0 _ _ _ T v [7] [6] [6] (bpush (bpush (bpush v 7) 6) 6) w1 f1 (by omega) rfl (by omega)
    num_nothing num_empty num_empty (by simp [bpush]) (by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega), bs]; rfl) (by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega), bs]; rfl) (by simp only [bpush, List.length_append, List.length_cons, List.length_nil]; omega) (by omega)
  rw [show (2 : UInt64).toNat = 2 from rfl, b0, show oneIf true = 1 from rfl, show oneIf false = 0 from rfl, show Kind.code .extended = 1 from rfl] at rd
  generalize reads F (bytesOf h1) 1 1 0 (bsize v + 65536) 0 2 (bsize v + 1) (bsize v + 2) t r.t (bpush (bpush (bpush v 7) 6) 6) = g at rd ⊢
  have ap : awkPattern s = ((readPat .extended true false (T.length + 1) 0 2 .nothing .empty .empty T).map (·.1)).filter fun p => room p ≤ 65536 := by rw [awkPattern, if_neg z0, o1]; rfl
  have bad : ∀ (v' : Buf), awkPattern s = none → Compiled n s h v t m ⟨h1, v', 0, 0⟩ := fun v' b => ⟨.inl rfl, k2, fun q => absurd rfl q, fun _ => b, fun q => absurd rfl q, fun r => absurd (show (0 : UInt64) = 1 from r) (by decide)⟩
  cases o4 : readPat .extended true false (T.length + 1) 0 2 .nothing .empty .empty T with
  | none =>
    rw [o4] at rd ap; have rd : g.i = 0 := rd
    rw [if_pos (by rw [rd]; rfl)]; exact bad _ ap
  | some a =>
    obtain ⟨p, l'⟩ := a
    rw [o4] at rd ap
    rcases rd with ⟨k1, k2⟩ | ⟨k1, _, _, _, lg, k3, k4⟩
    · rw [if_pos (by rw [k1]; rfl)]; exact bad _ (by rw [ap]; simp; omega)
    have lr := k3.2
    have lgb : g.b.length = v.length + lg.length := by rw [k4]; simp
    have lgs : lg.length < 2 ^ 58 := by rename_i h _; omega
    have gs : (bsize g.b).toNat = v.length + lg.length := by rw [size_at g.b (by omega), lgb]
    have gl : (bsize g.b - bsize v).toNat = lg.length := by rw [sub_nat _ _ (by omega), gs, bs]; omega
    by_cases rm : 65532 < bsize g.b - bsize v
    · rw [if_pos (by simp [rm])]
      rw [lt64, gl] at rm; simp only [UInt64.reduceToNat] at rm
      exact bad _ (by rw [ap]; simp; omega)
    rw [if_neg (by simp [rm, k1])]
    rw [lt64, gl] at rm; simp only [UInt64.reduceToNat] at rm
    have ap : awkPattern s = some p := by rw [ap]; simp; omega
    have fo : IsFor s p lg := ⟨ap, by omega, p.build, k3.1, rfl⟩
    rw [addText_eq N h1 i e s _ st' (by omega), k4]
    have e1 : e - i = UInt64.ofNat s.length := by rw [← st.len]; simp
    have e2 : bsize g.b - bsize v = UInt64.ofNat lg.length := by rw [← gl]; simp
    rw [k4] at e2 gs
    rw [e1, e2]
    have ev : bpush (bpush (v ++ lg ++ bytes' s) (UInt64.ofNat s.length)) (UInt64.ofNat lg.length) = v ++ (lg ++ (bytes' s ++ [UInt64.ofNat s.length, UInt64.ofNat lg.length])) := by simp [bpush]
    rw [ev]
    have again : ∀ lg', IsFor s p lg' → lg'.length = lg.length → Cached n (v ++ (lg' ++ (bytes' s ++ [UInt64.ofNat s.length, UInt64.ofNat lg.length]))) := by
      intro lg' f' l'
      obtain ⟨w, r, rfl, hw, en⟩ := cv
      refine ⟨w, _, by simp only [List.append_assoc, List.cons_append]; rfl, hw, ?_⟩
      have := en.snoc f' (by omega); rw [l'] at this; simpa using this
    refine ⟨.inr (.inl rfl), k2, fun _ => ?_, fun r => absurd (show (1 : UInt64) = 0 from r) (by decide), fun _ => ⟨again lg fo rfl, List.prefix_append _ _⟩, fun _ => ⟨p, ap, v, lg, _, rfl, gs, cv.size, fo, again⟩⟩
    simp only [List.length_append, List.length_cons, List.length_nil, show (bytes' s).length = s.length from List.length_map ..]; omega
/-! ### The end of a pattern -/
theorem slashEnd_eq (n : Nat) : ∀ (h : Buf) (i e : UInt64) (l : Bytes), Str h i e l → l.length < n → 0 < i.toNat → match slashed' l with
    | none => slashEnd n h i e = 0
    | some (a, r) => Str h i (slashEnd n h i e) a ∧ Str h (slashEnd n h i e) e (47 :: r) := by
  induction n with
  | zero => intro h i e l _ h; omega
  | succ n ih =>
    intro h i e l s hn i0
    rw [slashEnd]
    cases l with
    | nil => rw [if_pos (by simp [s.nil.2])]; rfl
    | cons c l =>
      obtain ⟨c1, c2, c3, c4⟩ := s.cons
      have sl := s.le
      rw [if_neg (by simp [c1])]; dsimp only
      rw [c2, byte_is c 47 (by decide), byte_is c 10 (by decide), bne, byte_is c 92 (by decide), show (47 : UInt64).toUInt8 = 47 from rfl, show (10 : UInt64).toUInt8 = 10 from rfl, show (92 : UInt64).toUInt8 = 92 from rfl]
      have go : ∀ (i' : UInt64) (w l' : Bytes) (o : Option (Bytes × Bytes)), Str h i i' w → Str h i' e l' → l'.length < n → o = (slashed' l').map (fun r => (w ++ r.1, r.2)) →
          match (motive := Option (Bytes × Bytes) → Prop) o with
          | none => slashEnd n h i' e = 0
          | some (a, r) => Str h i (slashEnd n h i' e) a ∧ Str h (slashEnd n h i' e) e (47 :: r) := by
        intro i' w l' o s1 s2 hn ho
        have := ih h i' e l' s2 hn (by have := s1.1; omega)
        cases q : slashed' l' with
        | none => rw [q] at this ho; subst ho; exact this
        | some x => rw [q] at this ho; subst ho; exact ⟨s1.join this.1, this.2⟩
      have one : Str h i (i + 1) [c] := by
        obtain ⟨k, a, b⟩ := (s.of_eq (show c :: l = [c] ++ l from rfl)).append
        have : k = i + 1 := UInt64.toNat_inj.1 (by have := a.1; simp at this; omega)
        rw [← this]; exact a
      simp only [List.length_cons] at hn
      by_cases q : c = 92
      · subst q
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
        cases l with
        | nil => rw [if_neg (by simp [c3.nil.2])]; rfl
        | cons d l =>
          obtain ⟨d1, d2, d3, d4⟩ := c3.cons
          rw [d2, bne, byte_is d 10 (by decide), show (10 : UInt64).toUInt8 = 10 from rfl, show slashed' (92 :: d :: l) = if d = 10 then none else (slashed' l).map fun r => (92 :: d :: r.1, r.2) by conv => { lhs; rw [slashed'.eq_def] }; rfl]
          by_cases q1 : d = 10
          · rw [if_pos q1, if_neg (by simp [q1])]
          · rw [if_neg q1, if_pos (by simp [q1, d1])]
            have i2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
            rw [i2] at d3
            simp only [List.length_cons] at hn
            have two : Str h i (i + 2) [92, d] := by
              obtain ⟨k, a, b⟩ := (s.of_eq (show 92 :: d :: l = [92, d] ++ l from rfl)).append
              have : k = i + 2 := UInt64.toNat_inj.1 (by have := a.1; rw [i2] at d4; simp at this; omega)
              rw [← this]; exact a
            exact go _ [92, d] l _ two d3 (by omega) rfl
      · have e1 : slashed' (c :: l) = if c = 47 then some ([], l) else if c = 10 then none else (slashed' l).map fun r => (c :: r.1, r.2) := by
          rw [slashed'.eq_def]; split
          · rename_i h; cases h; exact absurd rfl q
          · rename_i h; cases h; rfl
          · rename_i h; cases h
        rw [e1]
        by_cases q1 : c = 47
        · subst q1; rw [if_pos rfl, if_pos (by decide)]; exact ⟨Str.empty (by omega), s⟩
        rw [if_neg q1, if_neg (show ¬ decide (c = 47) = true by simpa using q1)]
        by_cases q2 : c = 10
        · rw [if_pos q2, if_pos (by simpa using q2)]
        rw [if_neg q2, if_neg (show ¬ decide (c = 10) = true by simpa using q2), if_pos (by simpa using q)]
        exact go _ [c] l _ one c3 (by omega) rfl
